#!/usr/bin/env perl
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# scan-agda-pragmas.pl FILE... — refuse Agda OPTIONS pragmas that set a warning flag.
#
# A module's own OPTIONS pragma overrides the command line, so a pragma that sets
# a warning flag can undo a gate's `-W error` for that module. Refused spellings:
# `-W` (with or without a space before its argument), `--warning`, and every
# unambiguous prefix of `--warning` that Agda accepts (`--warn`, `--wa`, ...): on
# Agda 2.6.3 `--warn=noerror` and `--wa=noerror` both disable `-W error`. No other
# Agda option contains `-W` or `--wa`; `--w` alone is ambiguous and Agda rejects it.
#
# The scan over-approximates what Agda reads, so it can refuse too much but never
# too little. It does not copy Agda's whitespace table: on Agda 2.6.3 NBSP, U+2003,
# U+2029, U+3000, VT and FF all separate pragma words, and a #-} after U+2028 or
# U+0085 ends a pragma. Instead:
#
#   * a pragma starts at `{-#`, then any run of non-letters, then `OPTIONS`;
#   * it ends only at a `#-}` after ASCII whitespace, or at the end of the file.
#     Agda never ends a pragma sooner than that (a #-} inside an option argument,
#     as in {-# OPTIONS --verbose=check#-}:0 -W noerror #-}, does not end it), so
#     the scan reads at least the whole pragma;
#   * `-W` or `--wa` anywhere inside it is refused, whatever character precedes it.
#
# A literate module (any name not ending in .agda: .lagda, .lagda.md, .lagda.tex,
# ...) is not scanned for pragmas at all. Agda blanks its prose and markup before it
# parses, so markup may sit inside a pragma (between `{-#` and `OPTIONS`, or around
# a #-} in prose that Agda never sees). The code it keeps stays at the same place
# in the file, so a refused option there is also present in the raw text after the
# file's first `{-#`. In a literate module every `-W` or `--wa` after the first
# `{-#` is therefore refused, prose included, for every literate format.
#
# Each file is opened and read explicitly; a file that cannot be read (missing,
# a dangling symlink, not a regular file, or a read that fails part-way) or that
# is not valid UTF-8 is an error, never a silent skip and never taken for an
# empty file.
#
# Output: one "FILE:LINE: text" line per refusal, LINE being where the pragma
#         starts (for a literate module, the line of the refused option).
# Exit:   0 no refusal; 3 at least one; 2 a file could not be read or decoded,
#         or no file given.

use strict;
use warnings;
use Encode ();

binmode STDOUT, ':encoding(UTF-8)';
binmode STDERR, ':encoding(UTF-8)';

if (!@ARGV) {
    print STDERR "scan-agda-pragmas: no files given\n";
    exit 2;
}

my ($found, $unreadable) = (0, 0);
for my $file (@ARGV) {
    my $fh;
    if (!(-f $file && -r _) || !open($fh, '<:raw', $file)) {
        print STDERR "scan-agda-pragmas: cannot read $file\n";
        $unreadable = 1;
        next;
    }
    # sysread reports each read error itself (undef), so a failed read is never
    # mistaken for an empty file, whatever close later returns.
    my ($raw, $read_error) = ('', '');
    while (1) {
        my $n = sysread($fh, my $buf, 65536);
        if (!defined $n) { $read_error = "$!"; last }
        last if $n == 0;
        $raw .= $buf;
    }
    if (!close($fh) && $read_error eq '') { $read_error = "$!" }
    if ($read_error ne '') {
        print STDERR "scan-agda-pragmas: error reading $file: $read_error\n";
        $unreadable = 1;
        next;
    }
    my $src = eval { Encode::decode('UTF-8', $raw, Encode::FB_CROAK) };
    if (!defined $src) {
        print STDERR "scan-agda-pragmas: $file is not valid UTF-8\n";
        $unreadable = 1;
        next;
    }
    my $line_at = sub { (substr($src, 0, $_[0]) =~ tr/\n//) + 1 };

    if ($file !~ /\.agda\z/) {
        my $open = index($src, '{-#');
        next if $open < 0;
        pos($src) = $open;
        my %seen;
        while ($src =~ /-W|--wa/g) {
            my $line = $line_at->($-[0]);
            next if $seen{$line}++;
            my ($text) = (split /\n/, $src, $line + 1)[$line - 1];
            $text =~ s/^\s+|\s+$//g;
            print "$file:$line: literate module, warning flag after a {-# (code and prose are not told apart): $text\n";
            $found = 1;
        }
        next;
    }

    while ($src =~ /\{-#[^A-Za-z]*OPTIONS(?<opts>.*?)(?:(?<=[ \t\n\r\f\x0B])#-\}|\z)/sg) {
        my ($start, $pragma, $opts) = ($-[0], $&, $+{opts});
        next unless $opts =~ /-W|--wa/;
        (my $hit = $pragma) =~ s/\s+/ /g;
        print "$file:" . $line_at->($start) . ": $hit\n";
        $found = 1;
    }
}
exit 2 if $unreadable;
exit 3 if $found;
exit 0;
