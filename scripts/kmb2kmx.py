#!/usr/bin/env python3
"""kmb2kmx.py IN.kmb OUT.kmx : converts a binary kickmix circuit to text.  Needs the kickmix library."""
import sys
import kickmix

circuit = kickmix.Circuit.from_file(sys.argv[1], format="kmb")
circuit.to_file(sys.argv[2], format="kmx")
print("qubits", circuit.num_qubits, "classical bits", circuit.num_bits)
