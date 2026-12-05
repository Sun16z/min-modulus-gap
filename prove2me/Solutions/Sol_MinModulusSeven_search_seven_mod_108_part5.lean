import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c0 : checkUnitRange 108 35 16 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c1 : checkUnitRange 108 35 21 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c2 : checkUnitRange 108 35 30 106 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c3 : checkRoot 108 2 3 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c4 : checkRoot 108 2 12 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert108.P5_c5 : checkRoot 108 2 20 31 = true := by decide +kernel

theorem solution :
    checkUnitRange 108 35 16 20 = true ∧
    checkUnitRange 108 35 21 29 = true ∧
    checkUnitRange 108 35 30 106 = true ∧
    checkRoot 108 2 3 11 = true ∧
    checkRoot 108 2 12 19 = true ∧
    checkRoot 108 2 20 31 = true :=
  ⟨MinModulusSeven.Cert108.P5_c0, MinModulusSeven.Cert108.P5_c1, MinModulusSeven.Cert108.P5_c2, MinModulusSeven.Cert108.P5_c3, MinModulusSeven.Cert108.P5_c4, MinModulusSeven.Cert108.P5_c5⟩
