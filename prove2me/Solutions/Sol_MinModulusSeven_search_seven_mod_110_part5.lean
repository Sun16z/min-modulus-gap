import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c0 : checkRoot 110 2 12 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c1 : checkRoot 110 2 22 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c2 : checkRoot 110 2 36 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c3 : checkRoot 110 5 6 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c4 : checkRoot 110 10 11 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c5 : checkRoot 110 11 12 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c6 : checkRoot 110 22 23 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert110.P5_c7 : checkRoot 110 55 56 109 = true := by decide +kernel

theorem solution :
    checkRoot 110 2 12 21 = true ∧
    checkRoot 110 2 22 35 = true ∧
    checkRoot 110 2 36 109 = true ∧
    checkRoot 110 5 6 109 = true ∧
    checkRoot 110 10 11 109 = true ∧
    checkRoot 110 11 12 109 = true ∧
    checkRoot 110 22 23 109 = true ∧
    checkRoot 110 55 56 109 = true :=
  ⟨MinModulusSeven.Cert110.P5_c0, MinModulusSeven.Cert110.P5_c1, MinModulusSeven.Cert110.P5_c2, MinModulusSeven.Cert110.P5_c3, MinModulusSeven.Cert110.P5_c4, MinModulusSeven.Cert110.P5_c5, MinModulusSeven.Cert110.P5_c6, MinModulusSeven.Cert110.P5_c7⟩
