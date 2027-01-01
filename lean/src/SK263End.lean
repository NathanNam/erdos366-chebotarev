import SK263Upper
import SK263Lower
import SK263Rate
import SK263Tails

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
variable {C : Type} [Fintype C] [Nonempty C]
  (p : Plan d G) (j : C → Alphabet d)
  (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
  (v : FinPlace E) (D₀ : ℝ)
local notation "R₀" => restrictTo d p j
local notation "S₀" => shiftSlope187 R₀ pr l (Finset.card (reserves245 d j)) D₀
local notation "M₀" => (1 : Matrix C C (𝓞 E))
local notation "b₀" => debit228 d p j sys pr l
local notation "ι₀" => cells229 R₀ C
local notation "ord₀" => (ι₀ ≃ Fin (Fintype.card ι₀))
local notation "F₀" => shiftCost187 R₀ sys pr l
set_option maxHeartbeats 9500000

local notation "k₀" => (Fintype.card C : ℝ)
local notation "f₀" => value228 R₀ sys pr l M₀ b₀
omit [IsGalois ℚ E]

include v in
/-- The three clipped sweeps on retained letters. The table of radii
is for the literal mixed rows, not for orthogonalized rows. -/
theorem shift263 {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (hG : 0 < G) (hi : Fintype.card I ≤ G) {H : ℝ} (hH : 0 < H)
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H)
    (word : Fin p.A ≃ (I → J)) (D : ℝ)
    (hd : ∀ z, p.floor z = D + ∑ i, a i (word z i))
    (w : Fin p.A × C → ℝ) {W R e : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (he : 0 ≤ e)
    (hw : ∀ i, price245 R₀ w i ≤ W)
    (hw' : (𝔼 i, price245 R₀ w i) = S₀)
    (L : ι₀ → (E →+* ℂ) → ℝ)
    (hm : ∀ (i : ι₀) (φ : E →+* ℂ),
      (𝔼 x, ‖φ (signal R₀ i.1.1 i.2 (M₀ i.1.2) x)‖^2) ≤ Real.exp (L i φ)^2)
    (hr : ∀ i, rate262 (L i) (modulus pr l) ≤ w i.1 + R) :
    let B := (G:ℝ)^6/2
    let μ := fun u => 𝔼 i, depth245 R₀ u i
    let b := radius203 G H
    let q := fun x => ∀ α c, |pieceNet228 d p sys pr l x α (j c) -
      x * chargeWidth228 d p pr l D₀ α (j c)| ≤ e
    (∀ α, p.floor α + B ≤ (G:ℝ)^250) →
    μ 0 + b ≤ (G:ℝ)^250 →
    (∀ u ∈ ({-B,B} : Set ℝ), q (μ u-b)) →
    q (μ 0+b) →
    ∀ t θ : ℝ, |t| ≤ (G:ℝ)^6/4 → |t+θ| ≤ (G:ℝ)^6/4 → 0 ≤ θ →
    |increment (shiftObs187 R₀ t) sys pr l M₀ (fun _ => θ) - θ * S₀| ≤
      8*θ*(3*budget203 G H W (k₀*R) (k₀*e))/(G:ℝ)^6 := by
  intro B μ b q htop hmid outer center t θ ht htθ hθ
  let A := budget203 G H W (k₀*R) (k₀*e)
  let c := b₀ + linear203 (price245 R₀ w) 0 (depth245 R₀ 0)
  have hlg : 0 ≤ Real.log G := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hG)
  have hb : 0 ≤ b := by unfold b radius203; positivity
  have hA : 0 ≤ A := by unfold A budget203 radius203 error203; positivity
  obtain ⟨o,ho⟩ := sort262 (fun i : ι₀ => p.floor i.1.1)
  have step (s t : Fin p.A × C → ℝ) (hst : s ≤ t) (h : ∀ i, t i ≤ (G:ℝ)^250) :
      step229 R₀ M₀ pr l v o s t w R e :=
    ordered262 R₀ M₀ pr l v o s t w R e L hst h hm hr he
  have hB : 0 < B := by unfold B; positivity
  have tails := tails263 R₀ hG hi hH a ha word D hd
  have up : ∀ u ∈ ({-B,B} : Set ℝ), F₀ u - (c + u*S₀) ≤ A := by
    intro u hu
    have hu' : u ≤ B := by
      rcases hu with h|h
      · exact (show u = -B from h).le.trans (neg_le_self hB.le)
      · exact (show u = B from h).le
    have hceil (i : Fin (restrictTo d p j).A × C) : depth245 R₀ u i ≤ (G:ℝ)^250 :=
      (add_le_add_right hu' _).trans (htop i.1)
    have hμ : μ u ≤ (G:ℝ)^250 := by
      have : Nonempty (Fin (restrictTo d p j).A) := ⟨⟨0,p.many⟩⟩
      have h := Finset.expect_le_expect (s:=Finset.univ) fun i _ => hceil i
      rw [Fintype.expect_const] at h
      exact h
    refine upper263 d p j sys pr l v D₀ o w u hW hR hw hw'
      (fun _ _ h => add_le_add_left (ho h) _) (tails u).2 (outer u hu) ?_
    exact step _ _ le_sup_right fun i =>
      max_le (hceil i) ((sub_le_self (μ u) hb).trans hμ)
  have low : c - F₀ 0 ≤ A := by
    have h := lower263 d p j sys pr l v D₀ o w 0 hW hR hw hw'
      (tails 0).1 center (step _ _ inf_le_right (fun _ => hmid))
    simpa only [zero_mul,add_zero] using h
  exact shiftTapBound187 R₀ sys pr l (Finset.card (reserves245 d j)) D₀ hG
    (three245 (shiftConvex187 R₀ sys pr l) hB hA
      (up _ (Set.mem_insert _ _)) (up B (by simp)) low) ht htθ hθ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift263
