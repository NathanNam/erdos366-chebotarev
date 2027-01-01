import SK1640End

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


variable {ι : Type} {u : Ultrafilter ι} {Λ : Series u}
  {V U T : ι → Type} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
  [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (T i)] [∀ i, Nonempty (T i)]
  {A : ∀ i, Env (V i)} {B : ∀ i, Env (U i)} {D : ∀ i, Env (T i)}
  {J : Type} (s : Finset J) {F : J → ι → Type}
  [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)] {I : J → Sector}
  (Q : ∀ j, Probe Λ (I j) (F j))
  (f : ∀ j i, V i → F j i) (g : ∀ j i, U i → F j i)
  (e : ∀ i, T i ≃ V i × U i) (he : ∀ᶠ i in u, (D i).IsIso ((A i).prod (B i)) (e i))
include he

theorem attachments1704 (fwd rev : Read Λ D) (X Y : J → Read Λ D)
    (h : ∀ j ∈ s, Read.Interp (1/2) (X j) (Y j)
      (((Q j).read (fun i z => f j i z.1 + g j i z.2) :
        Read Λ (fun i => (A i).prod (B i))).comap (fun i => e i)))
    (hx : ∀ j ∈ s, X j ≤ fwd) (hy : ∀ j ∈ s, Y j ≤ rev) :
    ∃ X₀ Y₀ : Read Λ D, Read.Interp (1/2) X₀ Y₀
      ((s.sup (fun j => (Q j).read (fun i z => f j i z.1 + g j i z.2)) :
        Read Λ (fun i => (A i).prod (B i))).comap (fun i => e i)) ∧ X₀ ≤ fwd ∧ Y₀ ≤ rev := by
  refine ⟨s.sup X,s.sup Y,?_,Finset.sup_le hx,Finset.sup_le hy⟩
  rw [Read.comap_finset_sup (he.mono fun _ h => h.local)]
  exact Read.interp_finset_sup h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.attachments1704
