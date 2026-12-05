import Definitions.Def_MinModulusSevenSearch

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c0 : checkUnitRange 112 47 21 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c1 : checkRoot 112 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c2 : checkRoot 112 2 10 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c3 : checkRoot 112 2 16 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c4 : checkRoot 112 2 24 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c5 : checkRoot 112 2 34 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c6 : checkRoot 112 2 54 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c7 : checkRoot 112 4 5 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c8 : checkRoot 112 7 8 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c9 : checkRoot 112 8 9 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert112.P5_c10 : checkRoot 112 14 15 111 = true := by decide +kernel

theorem solution :
    checkUnitRange 112 47 21 110 = true ∧
    checkRoot 112 2 3 9 = true ∧
    checkRoot 112 2 10 15 = true ∧
    checkRoot 112 2 16 23 = true ∧
    checkRoot 112 2 24 33 = true ∧
    checkRoot 112 2 34 53 = true ∧
    checkRoot 112 2 54 111 = true ∧
    checkRoot 112 4 5 111 = true ∧
    checkRoot 112 7 8 111 = true ∧
    checkRoot 112 8 9 111 = true ∧
    checkRoot 112 14 15 111 = true :=
  ⟨MinModulusSeven.Cert112.P5_c0, MinModulusSeven.Cert112.P5_c1, MinModulusSeven.Cert112.P5_c2, MinModulusSeven.Cert112.P5_c3, MinModulusSeven.Cert112.P5_c4, MinModulusSeven.Cert112.P5_c5, MinModulusSeven.Cert112.P5_c6, MinModulusSeven.Cert112.P5_c7, MinModulusSeven.Cert112.P5_c8, MinModulusSeven.Cert112.P5_c9, MinModulusSeven.Cert112.P5_c10⟩
