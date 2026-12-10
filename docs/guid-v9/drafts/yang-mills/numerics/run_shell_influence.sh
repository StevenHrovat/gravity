#!/bin/bash
# [numerics] production: SU(2) beta=2.3 (a*sqrt(sigma)~0.35), ell=4,6,8,10, base (pert=0) vs perturbed (pert=1); U(1) beta=2.0 Coulomb control
cd "$(dirname "$0")"; mkdir -p shell_runs
jobs_list=()
for ell in 10 8 6 4; do
  for pair in 1 2; do
    [ $ell = 4 ] && [ $pair = 2 ] && continue
    for pert in 0 1; do
      jobs_list+=("su2 2.3 $ell 12000 $((100*pair+10*ell+pert)) $pert shell_runs/su2_b2.3_l${ell}_p${pert}_s${pair}.json")
    done
  done
done
for ell in 8 6 4; do
  for pert in 0 1; do
    jobs_list+=("u1 2.0 $ell 12000 $((7000+10*ell+pert)) $pert shell_runs/u1_b2.0_l${ell}_p${pert}_s1.json")
  done
done
printf '%s\n' "${jobs_list[@]}" | xargs -P 8 -I{} sh -c 'python3 shell_influence.py {} > /dev/null 2>&1'
echo ALLDONE > shell_runs/ALLDONE
