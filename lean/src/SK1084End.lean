import SK1083End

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


open Gauss Degree PowerPrice Finset Asymptotic Real
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} {X D : Type} [Finite X] [Fintype D]
    (M : LocalModel B p) (c : Body M.lab X) (z : D → X → B) (H : ℝ)
    (g : D → ℕ → ℝ)
set_option maxHeartbeats 500000

def pile1084 := c + ∑ i, (Leg.series M.lab (z i) (g i)).atSite (up H)

variable [DecidableEq D]

def except1084 (i : D) :=
  c + ∑ k ∈ univ.erase i, (Leg.series M.lab (z k) (g k)).atSite (up H)

theorem replace1084 (i : D) (g' : D → ℕ → ℝ)
    (hg : ∀ k, k ≠ i → g' k = g k) {f : ℕ → ℝ} (hi : g' i = f) :
    except1084 M c z H g i + (Leg.series M.lab (z i) f).atSite (up H) =
    pile1084 M c z H g' := by
  rw [except1084,pile1084,add_assoc,← hi,
    ← sum_erase_add _ (fun k => (Leg.series M.lab (z k) (g' k)).atSite _) (mem_univ i)]
  congr 2
  exact sum_congr rfl fun k hk => by rw [hg k (mem_erase.mp hk).1]

theorem keep1084 (i : D) (hc : c.Sep) (b : Body M.lab X) (hb : c + b = c) :
    (except1084 M c z H g i).Sep ∧ except1084 M c z H g i + b = except1084 M c z H g i := by
  refine ⟨hc.add_right _,?_⟩
  rw [except1084,add_right_comm,hb]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pile1084
#print axioms Erdos366.Skeleton.Neutral.except1084
#print axioms Erdos366.Skeleton.Neutral.replace1084
#print axioms Erdos366.Skeleton.Neutral.keep1084
