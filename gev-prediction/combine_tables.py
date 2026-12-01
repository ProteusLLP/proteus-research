"""Merge calibration runs into the compact packaged lookup table."""
import json,sys
from pathlib import Path
import numpy as np
rows={}
for name in sys.argv[2:]:
    data=json.loads(Path(name).read_text())
    for r in data['rows']:
        v=np.asarray(r['validation_ratio']); se=np.asarray(r['validation_se']); raw=np.asarray(r['uncalibrated_ratio'])
        rows[r['n'],r['alpha']]=dict(n=r['n'],alpha=r['alpha'],power=data['power'],replicates=data['replicates'],accepted=r['accepted'],calibration_error=round(r['calibration_error'],6),validation_error=round(float(max(abs(v-1))),6),validation_se=round(float(max(se)),6),validation_error_plus_2se=round(float(max(abs(v-1)+2*se)),6),uncalibrated_error=round(float(max(abs(raw-1))),6),log_factors=[round(x,6) for x in r['log_factors']])
result={k:data[k] for k in ('version','knots','calibration_shapes','validation_shapes','seed')}; result['rows']=[rows[k] for k in sorted(rows)]
Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
