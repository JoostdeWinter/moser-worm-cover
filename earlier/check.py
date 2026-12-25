"""Run the two main verifications. Use --full for both alternative replays and controls."""
from pathlib import Path
import subprocess
import argparse
import sys

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also run alternative checkers and failure tests')
    args=parser.parse_args()
    programs=['verify.py','kite.py']
    if args.full:
        programs += ['audit.py','kite_audit.py','controls.py','examples.py']
    for name in programs:
        print('Checking',name,flush=True)
        subprocess.run([sys.executable,'-B',str(Path(__file__).with_name(name))],check=True)
    print('PASS. All requested checks completed.')

if __name__=='__main__':
    main()
