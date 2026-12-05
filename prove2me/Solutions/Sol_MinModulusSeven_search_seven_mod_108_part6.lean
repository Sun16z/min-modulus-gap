import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c0 : checkRoot 108 2 32 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c1 : checkRoot 108 2 56 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c2 : checkRoot 108 3 4 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c3 : checkRoot 108 4 5 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c4 : checkRoot 108 6 7 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c5 : checkRoot 108 9 10 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c6 : checkRoot 108 12 13 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c7 : checkRoot 108 18 19 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c8 : checkRoot 108 27 28 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c9 : checkRoot 108 36 37 107 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P6_c10 : checkRoot 108 54 55 107 = true := by decide +kernel

theorem solution :
    checkRoot 108 2 32 55 = true ∧
    checkRoot 108 2 56 107 = true ∧
    checkRoot 108 3 4 107 = true ∧
    checkRoot 108 4 5 107 = true ∧
    checkRoot 108 6 7 107 = true ∧
    checkRoot 108 9 10 107 = true ∧
    checkRoot 108 12 13 107 = true ∧
    checkRoot 108 18 19 107 = true ∧
    checkRoot 108 27 28 107 = true ∧
    checkRoot 108 36 37 107 = true ∧
    checkRoot 108 54 55 107 = true :=
  ⟨MinModulusSeven.Cert108.P6_c0, MinModulusSeven.Cert108.P6_c1, MinModulusSeven.Cert108.P6_c2, MinModulusSeven.Cert108.P6_c3, MinModulusSeven.Cert108.P6_c4, MinModulusSeven.Cert108.P6_c5, MinModulusSeven.Cert108.P6_c6, MinModulusSeven.Cert108.P6_c7, MinModulusSeven.Cert108.P6_c8, MinModulusSeven.Cert108.P6_c9, MinModulusSeven.Cert108.P6_c10⟩
