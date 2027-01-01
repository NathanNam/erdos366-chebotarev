import SK1018End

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
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable (P : Finset Nat.Primes) {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (bare : Read L.series A) (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

def windows1019 : Read L.series A :=
  bare ⊔ univ.sup fun k =>
    demand944 (Cut.full I) A (fun i j x => L.red j (σ (f k i (proj j x))))
      (bands1005 l h k)

theorem ordinary1019 (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j)) (levels : U → ℝ) (k : Fin N) :
    demand944 (Cut.full I) (tagged998 I A P U)
      (fun i j z => L.red j (signal1017 P σ proj U (f k i) j z)) (bands1005 l h k) ≤
    (windows1019 I A σ proj bare l h f).prod (noise986 L.series I (alphabet998 L P) levels) := by
  apply Read.le_iff.mpr
  intro W Z H
  have hx := (sees_finset_sup.mp (sees_sup.mp (sees_prod.mp H).1).2).2 k (mem_univ k)
  have ht (i : D) : ∀ᶠ j in L.U, (A j).Typed I (fun x => L.red j (σ (f k i (proj j x)))) :=
    (hv k i).mono fun j h₀ _ _ e => congrArg (L.red j) (congrArg σ (h₀ e))
  have hs := ((sees944 (Cut.full I) A
    (fun i j x => L.red j (σ (f k i (proj j x)))) ht (bands1005 l h k) W
    (fun j q => (Z j q).1)).mp hx).2
  refine (sees944 (Cut.full I) _ _ ?_ _ W Z).mpr ⟨H.assigns,hs⟩
  exact fun i => (hv k i).mono fun j h₀ _ _ e => congrArg (L.red j) (congrArg σ (h₀ e.1))

theorem raise1019 [WindowLaws L] (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) {t : ℝ} (ht : 0 ≤ t) :
    (windows1019 I A σ proj bare l h f).raise t =
    windows1019 I A σ proj (bare.raise t) l (fun k i => h k i + t) f := by
  refine Read.ext fun W x ha => ?_
  unfold windows1019
  rw [sees_raise ht,sees_sup,sees_sup,sees_raise ht,sees_finset_sup,sees_finset_sup]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns,and_iff_right ha]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  have hr (a : Fin N → D → ℝ) (i : D) : Radial 0 (bands1005 l a k i) :=
    ((isBand_Ico (hl k.castSucc i) _).window_rise ..).toRadial
  have hy (i : D) : ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (fun z => L.red j (σ (f k i (proj j z)))) :=
    (hv k i).mono fun j h₀ _ _ e => congrArg (L.red j) (congrArg σ (h₀ e))
  have he (i : D) (r : ℝ) :
      bands1005 l h k i r + t = max t (bands1005 l (fun j d => h j d + t) k i r) := by
    simp only [bands1005,rise]
    split
    · simp only [← max_add_add_right,zero_add,← max_assoc,max_eq_left ht]
    · simp [ht]
  rw [← sees_raise ht,radial1012 (Cut.full I) A
    (fun i j z => L.red j (σ (f k i (proj j z)))) hy _ _ (hr h) (hr _) ht he,
    sees_sup,sees_raise ht,sees_bot,and_iff_right hx.assigns]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.windows1019
#print axioms Erdos366.Skeleton.Neutral.ordinary1019
#print axioms Erdos366.Skeleton.Neutral.raise1019
