use File::Copy qw(copy);
$out_dir = 'out';
$pdf_mode = 1;
@default_files = ('main.tex');
END {
  if ($? == 0 && -e 'out/main.pdf') {
    copy('out/main.pdf','main.pdf') or die $!;
    copy('out/main.bbl','main.bbl') or die $! if -e 'out/main.bbl';
  }
}
