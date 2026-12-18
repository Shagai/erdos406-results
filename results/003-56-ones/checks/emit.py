"""Add output events to the four-length calculation. No output is trusted by Lean."""
from pathlib import Path
source = Path(__file__).with_name("rotations.cpp").read_text()
for key,label,expression in [('++prefixes;', 'P','n'), ('++kept72;', 'A','n'),
                             ('++single78;', 'B','a'), ('++kept78;', 'C','n'),
                             ('++kept54;', 'D','a'), ('++kept19;', 'E','a')]:
    assert source.count(key)==1
    source=source.replace(key,key+' std::cout << "' +label+' " << decimal('+expression+') << "\\n";')
print(source,end="")
