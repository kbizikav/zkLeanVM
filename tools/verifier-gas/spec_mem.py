# The phases of spec_all.py with the free memory pointer at the end of each (the number in brackets).
import runpy
from pathlib import Path
PROBES = [p[:4] + ("GasProbe.free()",) for p in runpy.run_path(str(Path(__file__).with_name("spec_all.py")))["PROBES"]]
