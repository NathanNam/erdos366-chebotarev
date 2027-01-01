import SK264End
import SK230End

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


open WindowPrice
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 16500

theorem average1757 {B C : Type} [Fintype B] [Fintype C] [Nonempty C]
    (s : ℝ) (f : B → ℝ) :
    linear203 (fun _ : B × C => s) 0 (fun i => f i.1 + 0) =
      linear203 (fun _ : B => s) 0 f := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [linear203,zero_add,add_zero,Fintype.expect_eq_sum_div_card,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm (Fintype.card B:ℝ),mul_div_mul_left _ _ hc]

variable {C : Type} [Fintype C] [Nonempty C] (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ) (D₀ : ℝ)
local notation "R₀" => restrictTo d p j
local notation "S₀" => shiftSlope187 R₀ pr l (Finset.card (reserves245 d j)) D₀
local notation "b₀" => debit228 d p j sys pr l
local notation "ι₀" => cells229 R₀ C
local notation "k₀" => (Fintype.card C:ℝ)
omit [IsGalois ℚ E]

def center1757 : Fin p.A → ℝ := fun _ =>
  shiftSlope187 R₀ pr 0 (reserves245 d j).card D₀

theorem identify1757 :
    discrepancy230 d p j pr sys.C (center1757 d p j pr D₀) l =
      shiftCost187 R₀ sys pr l 0 -
        (b₀ + linear203 (price245 R₀ (fun _ => S₀ / k₀)) 0 (depth245 R₀ 0)) := by
  have hw : weight230 d p (C:=C) pr (center1757 d p j pr D₀) l = fun _ => S₀ := by
    funext i
    simp only [weight230,center1757,shiftSlope187,fee,modulus,pow_zero,Nat.cast_one,Real.log_one]
    ring
  have hp := funext (uniform264 d p j S₀).2
  rw [discrepancy230,hw,hp,shiftGround187]
  have hlin : linear203 (fun _ : Fin (R₀).A × C => S₀) 0 (depth245 R₀ 0) =
      linear203 (fun _ : Fin p.A => S₀) 0 p.floor := average1757 (C:=C) S₀ p.floor
  erw [hlin]
  simp only [observedBase,debit228,normalizer,sub_div]
  ring

theorem sweep1757 {U M X H R e : ℝ}
    (hf : ∀ a, |p.floor a - X| ≤ H) (hR : 0 ≤ R) (he : 0 ≤ e)
    (htop : X+H ≤ (G:ℝ)^250)
    (hv : ∀ α c b z (φ : E →+* ℂ), ‖φ ((p.pkt α (j c)).value b z)‖ ≤ Real.exp U)
    (hmix : ∀ α (φ : E →+* ℂ), (∑ β, ‖φ (p.mix α β)‖) ≤ Real.exp M)
    (hr : rate262 (E:=E) (fun _ => U+M) (modulus pr l) ≤ S₀ / k₀ + R)
    (hlow : ∀ a c, |pieceNet228 d p sys pr l (X-H) a (j c) -
      (X-H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e)
    (hhigh : ∀ a c, |pieceNet228 d p sys pr l (X+H) a (j c) -
      (X+H) * chargeWidth228 d p pr l D₀ a (j c)| ≤ e) :
    |discrepancy230 d p j pr sys.C (center1757 d p j pr D₀) l| ≤ k₀ * (2*H*R + 2*e) := by
  obtain ⟨o,ho⟩ := sort262 (fun i : ι₀ => depth245 R₀ 0 i.1)
  let w : Fin p.A × C → ℝ := fun _ => S₀ / k₀
  have step (a b : Fin p.A × C → ℝ) (hab : a ≤ b) (hb : ∀ i, b i ≤ (G:ℝ)^250) :
      step229 R₀ (1 : Matrix C C (𝓞 E)) pr l sys.v₀ o a b w R e :=
    ordered262 R₀ (1 : Matrix C C (𝓞 E)) pr l sys.v₀ o a b w R e (fun _ _ => U+M)
      hab hb (mix264 d p j U M hv hmix) (fun _ => hr) he
  obtain ⟨hlo,_,hhi,_⟩ := nearby245 R₀ H X hf 0
  rw [add_zero X] at hhi
  have hm := (uniform264 d p j S₀).1
  have lower := lower245 d p j sys pr l sys.v₀ D₀ o w hf hR hm hhigh
    (step _ _ hhi (fun _ => htop))
  have upper := upper245 d p j sys pr l sys.v₀ D₀ o w hf hR hm 0 ho
    (by simpa only [add_zero] using hlow) (step _ _ hlo (fun i => (hhi i).trans htop))
  rw [zero_mul,add_zero] at upper
  rw [identify1757,abs_le]
  exact ⟨neg_le.mpr (by rw [neg_sub];exact lower),upper⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average1757
#print axioms Erdos366.Skeleton.Neutral.center1757
#print axioms Erdos366.Skeleton.Neutral.identify1757
#print axioms Erdos366.Skeleton.Neutral.sweep1757
