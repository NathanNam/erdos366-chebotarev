import SK1781End
import SK1559Cells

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


open Global366.GainLink.Packet
open WindowPrice
variable {v : FinPlace E} {κ : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 14500

theorem literal1796 (p : Plan d G) (Z : ScaledModel v κ) (g : Gal(E/ℚ))
    (i : ↥d.positiveMass) (k : Fin (batch G)) (bg : Test E (first d p).env)
    (T : ℝ) (D : Band) (H : ℝ) (j N l m : ℕ)
    (hκ : 0 < κ) (hj : 0 < j) (hjL : j ≤ Fintype.card L) (hn : 1 ≤ N)
    (hl : max 1 (Fintype.card L) + N - 1 ≤ l) (hm : l < m) (hH : 0 ≤ H)
    (he : D.hi * H ≤ Erdos366.Rho.top v.resPrime N l m) :
    let r := first d p
    let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
    (∀ α : Fin r.A, jet1559 r Z g j l m D H (r.value α k c) ≤
      Test.read Z (bg + own d p α i T)) →
    ∀ α : Fin r.A, jet1559 r Z g j l m D H
      (literal r α k (fun t => if c = t then 1 else 0)).x ≤
      Test.read Z (bg + currentOnly d p T) := by
  intro r c h α
  let R : Read Z.series (fun _ => r.env) := Test.read Z (bg + currentOnly d p T)
  have hx (a : Fin r.A) : jet1559 r Z g j l m D H (r.value a k c) ≤ R := by
    apply (h a).trans
    unfold R
    rw [Test.read_add,Test.read_add]
    refine sup_le_sup le_rfl ?_
    unfold currentOnly
    simp only [Test.read_sum]
    exact le_trans (Finset.le_sup (f := fun b => (own d p a b T).read Z) (Finset.mem_univ i))
      (Finset.le_sup (f := fun x => Finset.univ.sup (fun b => (own d p x b T).read Z))
        (Finset.mem_univ a))
  have hr : j + N - 1 ≤ l := by omega
  let m₀ := fun t : Padded d ⊕ Coord n S => if c = t then (1 : 𝓞 E) else 0
  refine combine1559 r (g := g) hκ hj hn hr hm D.pos hH he R 1 (fun _ => by simp)
    (signal r α k m₀) (fun _ : Empty => 0) (fun _ : Empty => fun _ => 0)
    Finset.univ (r.mix α) (fun a => r.value a k c)
    (literal r α k m₀).typed (fun a => a.elim) (fun a => r.typed a k c)
    (fun a => a.elim) (fun a _ => hx a) ?_
  intro y
  rw [one_mul, Fintype.sum_empty, zero_add]
  unfold signal
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [m₀]
  · intro b _ hbc
    simp [m₀, Ne.symm hbc]
  · simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.literal1796
