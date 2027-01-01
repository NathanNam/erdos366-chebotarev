import A64Source
import Y69Taps
import Y69Column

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

theorem compatible (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n m : ℕ) :
    Compatible (action Z E n m) (chooseRep (ordinary Z n m)) (fun _ => Over.l) := by
  intro a
  apply GermRing.eq.mp
  unfold action
  rw [represents]
  refine (congrArg (extend (ordinary Z n m) E) (wrap_left E (prism v.resPrime).A a)).trans ?_
  rw [extend_left,← represents (ordinary Z n m) a,GermRing.map_mk]

theorem all_columns (Z : ScaledModel v κ) (m : ℕ)
    (Q : BProbe Z.series I (fun i => Over E (T Z n i)))
    (hk : ∀ w, w ∈ columns _ _ _ (compatible Z E n m) Q) : Q.cap = 0 := by
  apply BProbe.cap_eq_zero.mpr
  apply combine Z
  intro d Ω x ht
  let w : (prism v.resPrime).R E := Algebra.TensorProduct.includeRight (R := ℤ) (Over.basis E d)
  have he := hk w
  rw [mem_columns,read_pull] at he
  have hh := (BProbe.has_pull.mp (ht.mono (BProbe.raw_mono he.le))).2
  refine hh.congr ?_
  filter_upwards [integer_action Z E n m (Over.basis E d)] with i hi
  funext ω
  change (action Z E n m).rep w i * Over.l (x i ω) = _
  rw [show (action Z E n m).rep w i = Over.r (Over.basis E d) from
    hi.trans (Over.literal_modO (t_cast Z n i) _),mul_comm]

end
end Erdos366.Cyclic
