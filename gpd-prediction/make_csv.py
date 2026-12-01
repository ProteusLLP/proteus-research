"""Combine JSON calibration runs into a compact reproducible CSV lookup table."""
import csv,json,sys
from pathlib import Path
import numpy as np
rows={}
for name in sys.argv[2:]:
    data=json.loads(Path(name).read_text())
    for r in data['rows']:
        n,a=r['n'],r['alpha']; v=np.asarray(r['validation_ratio']); se=np.asarray(r['validation_se'])
        item=[n,a,data['power'],data['replicates'],r['calibration_error'],max(abs(v-1)),max(abs(v-1)+2*se),int(r['accepted']),*r['log_factors']]
        rows[n,a]=item
with open(sys.argv[1],'w',newline='') as f:
    writer=csv.writer(f); writer.writerow(['n','alpha','power','replicates','calibration_error','validation_error','validation_error_plus_2se','accepted',*[f'h{i}' for i in range(23)]])
    for key,item in sorted(rows.items()): writer.writerow([f'{x:.8g}' for x in item])
