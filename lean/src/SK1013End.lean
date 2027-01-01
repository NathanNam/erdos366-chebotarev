import SK1012End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U X D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector) [Finite X] [Nonempty X]
    (A : Env X) (P : Finset Nat.Primes) {F : Type} [Field F]
    (σ : F →+* L.B) [Fintype D] {N : ℕ}
set_option maxHeartbeats 12700000
set_option maxRecDepth 52000

variable (bare : Read L.series (fun _ => A)) (l : Fin (N+1) → D → ℝ)
  (h : Fin N → D → ℝ) (f : Fin N → D → X → F)

theorem windows1013 [WindowLaws L] (hv : ∀ k i, A.Typed I (f k i))
    (hl : ∀ k i, 0 < l k i) {t : ℝ} (ht : 0 ≤ t) :
    (windows1005 I A σ bare l h f).raise t =
    windows1005 I A σ (bare.raise t) l (fun k i => h k i + t) f := by
  refine Read.ext fun W x ha => ?_
  unfold windows1005
  rw [sees_raise ht,sees_sup,sees_sup,sees_raise ht,sees_finset_sup,sees_finset_sup]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns,and_iff_right ha]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  have hr (a : Fin N → D → ℝ) (i : D) : Radial 0 (bands1005 l a k i) :=
    ((isBand_Ico (hl k.castSucc i) _).window_rise ..).toRadial
  have hy (i : D) : ∀ᶠ j in L.U, A.Typed (Cut.full I).I (fun z => L.red j (σ (f k i z))) :=
    .of_forall fun j _ _ e => congrArg (L.red j) (congrArg σ (hv k i e))
  have he (i : D) (r : ℝ) :
      bands1005 l h k i r + t = max t (bands1005 l (fun j d => h j d + t) k i r) := by
    simp only [bands1005,rise]
    split
    · simp only [← max_add_add_right,zero_add,← max_assoc,max_eq_left ht]
    · simp [ht]
  rw [← sees_raise ht,radial1012 (Cut.full I) (fun _ => A)
    (fun i j z => L.red j (σ (f k i z))) hy _ _ (hr h) (hr _) ht he,
    sees_sup,sees_raise ht,sees_bot,and_iff_right hx.assigns]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windows1013
