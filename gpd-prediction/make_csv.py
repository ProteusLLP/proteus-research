"""Combine calibration JSON runs into the reproducible CSV lookup table."""
import json,sys
from pathlib import Path
import numpy as np
rows={}
for name in sys.argv[2:]:
    data=json.loads(Path(name).read_text())
    for r in data['rows']:
        n,a=r['n'],r['alpha']; v=np.asarray(r['validation_ratio']); se=np.asarray(r['validation_se'])
        item=[n,a,data['power'],data['replicates'],r['calibration_error'],max(abs(v-1)),max(abs(v-1)+2*se),int(r['accepted']),*r['log_factors']]
        rows[n,a]=item
header=['n','alpha','power','replicates','calibration_error','validation_error','validation_error_plus_2se','accepted',*[f'h{i}' for i in range(23)]]
lines=[','.join(header)]
for _,item in sorted(rows.items()):
    n,a,power,reps,ce,ve,ue,accepted,*h=item
    # Fixed publication precision, first normalising to eight significant digits.
    norm=lambda x:float(f'{x:.8g}')
    errors=[f'{round(norm(x)*1e8)/1e8:.8f}' for x in (ce,ve,ue)]
    factors=[f'{round(norm(x)*1e6)/1e6:.6f}' for x in h]
    lines.append(','.join([str(n),str(a),str(power),str(reps),*errors,str(accepted),*factors]))
Path(sys.argv[1]).write_text('\n'.join(lines)+'\n')
