import SK1041End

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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} 
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 1050000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

def layers1042 (m : L.I) : Read (L.lab m).series (fun j => A (m,j)) :=
  univ.sup fun k => univ.sup fun i =>
    ((L.lab m).layer (Cut.full I) .id 0 (Zooming.phys L m (bands1005 l h k i))).read
      (fun j x => L.red (m,j) (σ (f k i (proj (m,j) x))))

theorem pack1042 (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j)) :
    windows1019 I A σ proj ⊥ l h f = Read.pack L.u (layers1042 I A σ proj l h f) := by
  unfold windows1019 layers1042 demand944
  rw [bot_sup_eq, Read.pack_finset_sup]
  apply Finset.sup_congr rfl
  intro k _
  rw [Read.pack_finset_sup]
  apply Finset.sup_congr rfl
  intro i _
  exact Zooming.read_view L ((hv k i).mono fun j ht _ _ e =>
    congrArg (L.red j) (congrArg σ (ht e)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layers1042
#print axioms Erdos366.Skeleton.Neutral.pack1042
