import SK1636End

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
  {X U T : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (T i)] [∀ i, Nonempty (T i)]
  {A : ∀ i, Env (X i)} {B : ∀ i, Env (U i)} {D : ∀ i, Env (T i)}
  (R : Read Λ A) (S₀ : Read Λ B)
  {J : Type} (s : Finset J) {F : J → ι → Type}
  [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)] {I : J → Sector}
  (Q : ∀ j, Probe Λ (I j) (F j))
  (f : ∀ j i, X i → F j i) (g : ∀ j i, U i → F j i)
  (hf : ∀ j ∈ s, ∀ᶠ i in u, (A i).Typed (I j) (f j i))
  (hg : ∀ j ∈ s, ∀ᶠ i in u, (B i).Typed (I j) (g j i))
  (e : ∀ i, T i ≃ X i × U i) (he : ∀ᶠ i in u, (D i).IsIso ((A i).prod (B i)) (e i))
include hf hg he

theorem split1639 (M : Read Λ D) (hm : M = (R.prod S₀).comap (fun i => e i))
    (L Y : Read Λ D)
    (hint : Read.Interp (1/2) L Y (M ⊔
      ((s.sup (fun j => (Q j).read (fun i z => f j i z.1 + g j i z.2)) :
        Read Λ (fun i => (A i).prod (B i))).comap (fun i => e i)))) :
    M.cost + ((S₀ ⊔ s.sup (fun j => (Q j).read (g j))).cost - S₀.cost) ≤
      (1/2 : ℝ) • (L.cost + Y.cost) := by
  have hi := hint.cost (by constructor <;> norm_num)
  have hh := joint1636 R S₀ s Q f g hf hg
  have hl := he.mono fun _ h => h.local
  rw [hm,← Read.comap_sup hl, Read.cost_comap he] at hi
  rw [hm,Read.cost_comap he]
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← smul_add] at hi
  exact le_trans ((le_sub_iff_add_le'.mp hh)) hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1639
