import SK143End

/-! Spectral 8735–8743 and 13283–13288. Evaluate the actual mixed
test on each assignment. No price or supply law is used. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

def takeFirst (w : (XZ d p).Ω) : (first d p).Ω :=
  fun i => w (i.1, onX d i.2)

def takeSpare (w : (XZ d p).Ω) : (spare d p).Ω :=
  fun i => w (i.1, .inr (.inr i.2))

theorem takeFirst_local : (XZ d p).env.Local (first d p).env (takeFirst d p) :=
  fun _ _ _ he i => he (i.1, onX d i.2)

theorem takeSpare_local : (XZ d p).env.Local (spare d p).env (takeSpare d p) :=
  fun _ _ _ he i => he (i.1, .inr (.inr i.2))

variable (M : Matrix (TestIndex d) (Current d) (𝓞 E)) (a : Fin p.A)
  (b : Fin (batch G)) (j : TestIndex d)

/-- Evaluate both single-family rows on the projections of the same assignment. -/
theorem mixed_signal_add (w : (XZ d p).Ω) :
    signal (XZ d p) a b (mixedRows d M j) w =
      signal (first d p) a b (M j) (takeFirst d p w) +
      signal (spare d p) a b (M j) (takeSpare d p w) := by
  unfold signal
  dsimp only [XZ, Calibration.first, spare, restrictTo]
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Alphabet, Letters, Tail, Fintype.sum_sum_type]
  rw [← add_assoc]
  rfl

/-- Priming always acts by the same matrix across the packet index. -/
def primedValue (r : Readings E (Current d) G) (k : Fin r.A) (c : Current d)
    (w : r.Ω) : 𝓞 E := ∑ i, r.mix k i * r.value i b c w

theorem signal_primed (r : Readings E (Current d) G) (k : Fin r.A) (w : r.Ω) :
    signal r k b (M j) w = ∑ c, M j c * primedValue d b r k c w := by
  unfold signal primedValue
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def mixedRowValue (w : (XZ d p).Ω) : 𝓞 E :=
  ∑ c, M j c * (primedValue d b (first d p) a c (takeFirst d p w) +
    primedValue d b (spare d p) a c (takeSpare d p w))

theorem mixed_signal_row :
    signal (XZ d p) a b (mixedRows d M j) = mixedRowValue d p M a b j := by
  funext w
  rw [mixed_signal_add]
  refine (congrArg₂ (· + ·) (signal_primed d M b j (first d p) a (takeFirst d p w))
    (signal_primed d M b j (spare d p) a (takeSpare d p w))).trans ?_
  erw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (mul_add _ _ _).symm

theorem mixedTyped : (XZ d p).env.Typed p.out (mixedRowValue d p M a b j) := by
  rw [← mixed_signal_row]
  exact (literal (XZ d p) a b (mixedRows d M j)).typed

def mixedExact : WindowPrice.Tap E (XZ d p).env :=
  ⟨.full p.out, mixedRowValue d p M a b j, mixedTyped d p M a b j, 0⟩

theorem mixedLiteral :
    literal (XZ d p) a b (mixedRows d M j) = mixedExact d p M a b j := by
  apply WindowPrice.Tap.ext
  · rfl
  · exact mixed_signal_row d p M a b j
  · rfl

/-- Exact multiset equality, retaining the prior and each row height. -/
theorem mixedTest_rows (h : TestIndex d → ℝ) (pr : Finset Nat.Primes) (l : ℕ) :
    mixedTest d p pr l M h = base (XZ d p) pr l +
      ∑ a, ∑ b, ∑ j, WindowPrice.Test.tap (mixedExact d p M a b j) (p.floor a + h j) := by
  unfold mixedTest extension
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun q => WindowPrice.Test.tap q (p.floor i + h z))
    (mixedLiteral d p M i k z)

end
end Erdos366.Skeleton.Neutral

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone Erdos366.LeafScale
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n) (p : Plan d G)

/-- Place a pair of assignments onto the actual three summands. -/
def assembleXZ (u : (first d p).Ω × (spare d p).Ω) : (XZ d p).Ω := by
  rintro ⟨a,c⟩
  rcases c with k | j | z
  · exact u.1 (a,.inl k)
  · exact u.1 (a,.inr j)
  · exact u.2 (a,z)

def iso : ((first d p).Ω × (spare d p).Ω) ≃ (XZ d p).Ω where
  toFun := assembleXZ d p
  invFun w := (takeFirst d p w, takeSpare d p w)
  left_inv u := by
    apply Prod.ext
    · funext i
      rcases i with ⟨a, k | j⟩ <;> rfl
    · funext i
      rcases i with ⟨a,z⟩
      rfl
  right_inv w := by
    funext i
    rcases i with ⟨a,k | j | z⟩ <;> rfl

theorem iso_env : ((first d p).env.prod (spare d p).env).IsIso (XZ d p).env (iso d p) := by
  intro I u v
  constructor
  · rintro ⟨h₁,h₂⟩ ⟨a,k | j | z⟩
    · exact h₁ (a,.inl k)
    · exact h₁ (a,.inr j)
    · exact h₂ (a,z)
  · intro h
    have rel := And.intro (takeFirst_local d p h) (takeSpare_local d p h)
    change ((first d p).env.prod (spare d p).env).rel I
      ((iso d p).symm (iso d p u)) ((iso d p).symm (iso d p v)) at rel
    simpa only [Equiv.symm_apply_apply] using rel

end
end Erdos366.Skeleton.Neutral
