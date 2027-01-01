import SK1203End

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
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)


def crop1204 (f : ℝ → ℝ) (b D r : ℝ) := min (f r) (b+D/r)

theorem radial1204 {f : ℝ → ℝ} (hf : Radial 0 f) {b D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ D) :
    Radial 0 (crop1204 f b D) :=
  hf.of_le (hf.measurable.min (measurable_const.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr) (add_nonneg hb (div_nonneg hd hr.le)))
    (fun _ _ => min_le_left ..)

variable {I : Sector} (hp : I.Partition p)
    {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    {A₀ : ∀ k, Env (X k)} (x : ∀ k, X k → M.R k)

def focus1204 (j : ↥p) : Cut := ⟨I,j,hp.le j.property⟩

def capped1204 : Read M.series A₀ :=
  univ.sup fun j : ↥p => (M.view (focus1204 hp j) .id 0
    (crop1204 t.cap (a j) d)).read x

theorem defect1204 (J : Cut) {f : ℝ → ℝ} (hf : Radial 0 f)
    {b D : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ D) :
    (M.view J .id 0 f).defect (M.view J .id 0 (crop1204 f b D)) =
      toll M J.J (listen b D f) := by
  have hg := radial1204 hf hb hd
  have he (r) : f r - crop1204 f b D r = listen b D f r := by
    rw [crop1204,← max_sub_sub_left,sub_self]
    rfl
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ J.le,
    Probe.defect_of_ge (M.win_mono hg hf (fun _ _ => min_le_left ..)),
    len_win _ _ hf,len_win _ _ hg,toll_sub _ _ hf hg,funext he]

theorem compare1204 (hne : Nonempty ↥p) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (ht : t.Valid) (ha : ∀ j, 0 ≤ a j) (hd : 0 ≤ d) :
    ((M.win I .id 0 t.cap).read x : Read M.series A₀).UB
      (capped1204 M a d t hp x) (∑ j : ↥p, toll M j.val (listen (a j) d t.cap)) := by
  have key : (univ.sup fun j : ↥p => (M.view (focus1204 hp j) .id 0 t.cap).read x :
      Read M.series A₀) = (M.win I .id 0 t.cap).read x := by
    refine Read.ext fun W z hz => ?_
    simp only [World.sees_finset_sup, World.sees_read hx, hz, Finset.mem_univ, true_and,
      forall_true_left]
    refine Iff.trans (forall_congr' fun j => (World.sees_read (show ∀ᶠ k in M.U,
      (A₀ k).Typed (focus1204 hp j).I (x k) from hx)).trans (and_iff_right hz)) ?_
    exact (has_full_iff (L:=M) (W:=W) (x:=fun k w => x k (z k w)) hp hne ht.radial_cap).symm
  rw [← key]
  refine Read.ub_finset_sup fun j _ => (Probe.read_ub hx _ _).weaken ?_
  exact (defect1204 M (focus1204 hp j) ht.radial_cap (ha j) hd).le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.crop1204
#print axioms Erdos366.Skeleton.Neutral.radial1204
#print axioms Erdos366.Skeleton.Neutral.focus1204
#print axioms Erdos366.Skeleton.Neutral.capped1204
#print axioms Erdos366.Skeleton.Neutral.defect1204
#print axioms Erdos366.Skeleton.Neutral.compare1204
