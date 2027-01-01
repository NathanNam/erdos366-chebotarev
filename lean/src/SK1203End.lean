import SK1202End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World

theorem filled1203 (hp : v.resPrime ∈ P₀)
    {h D : ℝ} (hh : 0 < h) (hd : 0 < D)
    {f : ℝ → ℝ} (hf : Radial 0 f)
    (he : ∀ r, 0 < r → f r ≤ max 0 (h-D/r)) :
    ((M.win I .id 0 f).read (val1163 P₀ M ι₀) :
      Read M.series (atom1163 I P₀ M)).cost = toll M I f := by
  let g := fun r => max 0 (h-D/r)
  have hg : Radial 0 g := Radial.hinge 0 h hd
  let G := M.win I .id 0 g
  let F := M.win I .id 0 f
  have k := typed1163 I P₀ M ι₀
  have hFG : F ≤ G := M.win_mono hf hg he
  have heq : G.len = (G.read (val1163 P₀ M ι₀) :
      Read M.series (atom1163 I P₀ M)).cost := hinge1163 I P₀ M ι₀ hp hh hd
  rw [← len_win M I hf]
  refine le_antisymm ?_ ?_
  · have e := (Probe.read_ub_bot k F).cost
    rw [Read.cost_bot,zero_add,Probe.defect_of_ge (M.tap_le_win_zero hf),
      Probe.len_tap_zero,sub_zero] at e
    exact e
  have e := (Probe.read_ub k G F).cost
  rw [← heq,Probe.defect_of_ge hFG] at e
  have h := sub_le_iff_le_add.mpr e
  rw [sub_sub_cancel] at h
  exact h

theorem under1203 {t : Curve 0} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (r : ℝ) (hr : 0 < r) :
    listen a d t.cap r ≤ max 0 (t.H-a-(t.Q+d)/r) := by
  refine (listen_mono (a:=a) (d:=d) (t.cap_le_full r)).trans_eq ?_
  have hv : 0 ≤ a+d/r := add_nonneg ha (div_nonneg hd hr.le)
  rw [listen,Curve.full,← max_sub_sub_right,← max_assoc,max_eq_left (sub_nonpos.mpr hv)]
  congr 1
  ring

variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)

abbrev space1203 (k : M.ι) := ↥p → alphabet998 M P₀ k
abbrev env1203 (k : M.ι) := Env.pi (fun j : ↥p => atom1163 j.val P₀ M k)

def seeds1203 :=
  Read.pi fun j : ↥p => (Read.raise ⊥ (a j) : Read M.series (atom1163 j.val P₀ M))

def ears1203 :=
  Read.pi fun j : ↥p =>
    ((M.win j.val .id 0 (listen (a j) d t.cap)).read (val1163 P₀ M ι₀) :
      Read M.series (atom1163 j.val P₀ M)).raise (a j)

theorem bill1203 (hp : v.resPrime ∈ P₀) (ht : t.Valid)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, a j < t.H) (hd : 0 ≤ d) :
    (ears1203 P₀ M ι₀ a d t).cost =
      (seeds1203 P₀ M a).cost + ∑ j : ↥p, toll M j.val (listen (a j) d t.cap) := by
  rw [ears1203,seeds1203,Read.pi_cost,Read.pi_cost,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Read.cost_raise _ (ha j),Read.cost_raise _ (ha j),Read.cost_bot,zero_add,add_comm]
  exact congrArg (_ + ·) (filled1203 j.val P₀ M ι₀ hp (sub_pos.mpr (hb j))
    (add_pos_of_pos_of_nonneg ht.Q hd) (radial_listen (ha j) hd ht.radial_cap)
    (under1203 (ha j) hd))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.filled1203
#print axioms Erdos366.Skeleton.Neutral.under1203
#print axioms Erdos366.Skeleton.Neutral.space1203
#print axioms Erdos366.Skeleton.Neutral.env1203
#print axioms Erdos366.Skeleton.Neutral.seeds1203
#print axioms Erdos366.Skeleton.Neutral.ears1203
#print axioms Erdos366.Skeleton.Neutral.bill1203
