import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c0 : checkUnit 104 47 7 8 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c1 : checkUnit 104 47 7 65 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c2 : checkUnitRange 104 47 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c3 : checkUnitRange 104 47 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c4 : checkUnitRange 104 47 10 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c5 : checkUnitRange 104 47 13 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c6 : checkUnitRange 104 47 26 102 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert104.P2_c7 : checkRoot 104 2 3 13 = true := by decide +kernel

theorem solution :
    checkUnit 104 47 7 8 64 = true ∧
    checkUnit 104 47 7 65 103 = true ∧
    checkUnitRange 104 47 8 8 = true ∧
    checkUnitRange 104 47 9 9 = true ∧
    checkUnitRange 104 47 10 12 = true ∧
    checkUnitRange 104 47 13 25 = true ∧
    checkUnitRange 104 47 26 102 = true ∧
    checkRoot 104 2 3 13 = true :=
  ⟨MinModulusSeven.Cert104.P2_c0, MinModulusSeven.Cert104.P2_c1, MinModulusSeven.Cert104.P2_c2, MinModulusSeven.Cert104.P2_c3, MinModulusSeven.Cert104.P2_c4, MinModulusSeven.Cert104.P2_c5, MinModulusSeven.Cert104.P2_c6, MinModulusSeven.Cert104.P2_c7⟩
