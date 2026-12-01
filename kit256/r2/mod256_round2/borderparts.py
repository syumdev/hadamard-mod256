import json,sys,numpy as np
from coresearch import partitions
from coupled import write
rem=json.load(open(str(__import__('pathlib').Path(__file__).resolve().parent/'prior_remaining_orders.json')))
for n in rem:
 m=n//4-1
 for c,d in partitions(m,int(sys.argv[1])):write(m,c,d)
