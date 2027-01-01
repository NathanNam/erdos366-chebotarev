import BO78Volume
import BO78Letters

namespace Erdos366.RingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Erdos366.AgreeGate
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
open Erdos366.FreshGate Erdos366.TapPrice Erdos366.Projection
variable {O V β : Type} [CommRing O] {b : ℕ} [Fintype V] [Fintype β]
    {A : Sites O V b} {d : β → V → ℕ}
    {M : β → Matrix (Fin b) (Fin b) O} {L : β → Set (Fin b → O)}

/-- A fresh input for each leaf, reduction of the global transformed
vectors, the original gates and one full output tap. -/
def matrixRead (T : Series u) (tag : β → Sector) (s : Tree β Unit)
    (A : Sites O V b) (M : β → Matrix (Fin b) (Fin b) O)
    (L : β → Set (Fin b → O)) [∀ i, Fintype ↥(L i)] [∀ i, Nonempty ↥(L i)]
    (n : V → ℕ) (h : ℝ) (p : Asymptotic u) :=
  ProjectedQuote (letters T tag (fun i => ↥(L i))) ambient (mult (localData A) n)
    (fun i _ x => reduction A n (transformed A M L i (x i))) s
    (targets (fun _ => ∀ i, ↥(L i))
      [tapTest T (rootSector s) (fun _ => AddMonoidHom.id (Batch (localData A) n)) (le_refl h)]) p

def Bounds (T : Series u) (S : Shape) (G : ℝ) (J : Sector)
    (tag : β → Sector) (s : Tree β Unit) (n : V → ℕ) (h B : ℝ)
    (a : Labels A M L d) :=
  let X := alphabetData A M L a
  letI : ∀ i, Fintype ↥(L i) := fun i => Fintype.ofEquiv _ (reword X i)
  letI : ∀ i, Nonempty ↥(L i) := fun i => ⟨reword X i 0⟩
  (∀ k, Function.Surjective (reduction A k)) ∧
  Real.log (Nat.card (Batch (localData A) n)) = ∑ i, Real.log (Nat.card ↥(L i)) ∧
  (∀ q : List (Slot n),
    Together (quotientPrice T tag s X q h) (fieldPrice T (fields A) tag d s q h)
      (4 * 2^levels S * h * B)) ∧
  ∀ e w c : ℝ, 0 < c → ∑ i, Real.log (Nat.card ↥(L i)) = (b:ℝ)*e*w →
    (∀ v, c*b ≤ n v) →
      (∃! p, matrixRead T tag s A M L n h p) ∧
      ∀ p, matrixRead T tag s A M L n h p → Asymptotic.const u
        ((b:ℝ)*J.mass*(h*e*w*(1-rate S (offset G) (c*b)-penalty (levels S) (offset G) B))) ≤ p

theorem matrix_price {S : Shape} {G C : ℝ} {J : Sector}
    (cmp : Comparison T S G C J) {n : V → ℕ} {B h : ℝ}
    {tag : β → Sector} {s : Tree β Unit} (hn : ∀ v, 0 < n v)
    (hb : 1 ≤ B) (top : ∀ v, (n v:ℝ) ≤ B)
    (lim : B ≤ (⌈Real.exp ((Real.log G)^2)⌉₊:ℝ) * G^C)
    (q : Aligned S (offset G) J n tag d s)
    (a : Labels A M L d) (hh : 0 ≤ h) :
    Bounds T S G J tag s n h B a := by
  have bp : 0 < (b : ℝ) := by exact_mod_cast A.pos
  refine ⟨from_leaf a q hn,balance a q,?_,?_⟩
  · exact (cmp V (fields A) n hn B hb top lim β tag d s q (localData A)
      (alphabetData A M L a) h hh).1
  · intro e w c cp eq len
    exact from_comparison (alphabetData A M L a) cmp hn hb top lim q hh bp cp
      ((sum_size a q).symm.trans eq) len

end
end Erdos366.RingGate
