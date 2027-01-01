import Y69Base
import Y69Drop
import Y69AlgBase

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

theorem single (I : Sector) {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :
    Single (chooseRep (ordinary Z (l+1) m)) (block B I hx) x (width b) := by
  intro z hz hy Q hq hp ht
  rw [star_of_eq _ _ (on_bracket Z _ _ z)] at ht
  have hcast : ordinary Z (l+1) m (p:(prism v.resPrime).A) =
      GermRing.mk _ (fun i => (p : T Z (l+1) i)) := by
    rw [map_natCast,← map_natCast (GermRing.mk (X:=T Z (l+1)) Z.U.toFilter)]
    rfl
  rw [star_of_eq _ _ hcast] at hp
  exact Erdos366.Columns.bound B I hx hz hy Q hq ht.le hp.le

theorem multi_cap (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (P : BProbe Z.series I (T Z n)) :
    (multi Z E P).cap = (Fintype.card (Over.Ix E):ℝ) * P.cap := by
  have he := tensor_measure Z E P
  rw [Probe.cap_zero,Probe.cap_zero,P.len_raw] at he
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap,← nsmul_eq_mul,map_nsmul]
  exact he

theorem scalar_bound (I : Sector) (hb : 0 < width b)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (hu : u ≠ 0)
    {a : (prism v.resPrime).R E} {r : ℝ} (hr : ScalarSeries u (l+1) a r) :
    ((action Z E (l+1) m).ker a (multi Z E (block B I hx))).cap ≤ r * width b := by
  exact one_sided _ _ _ (compatible Z E (l+1) m) _ (block B I hx) _ _
    (stable_multi Z E _ (stable_one Z I _)) (scalar_pull Z E _ (stable_one Z I _))
    (single B I hx) (all_columns Z m) a _
    (sup_le_sup_right (tensor_ann B E I hb hx hu).ge _) hr

end
end Erdos366.Cyclic
