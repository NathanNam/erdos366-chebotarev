import SK1781Request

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
variable (r : Readings E (Padded d ⊕ Coord n S) G)
theorem supply1781 (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (own : Fin r.A → ↥d.positiveMass → ℝ → WindowPrice.Test E r.env)
    (allMarkers : ℝ → WindowPrice.Test E r.env)
    (produce :
      ∀ (v : FinPlace E) (κ : ℝ), 0 < κ → ∀ (Z : ScaledModel v κ),
      ∀ s T : ℝ, 0 < s → 0 ≤ T → T ≤ s * (G:ℝ)^300 →
      ∀ (g : Gal(E/ℚ)) (a b : ℕ), markRun d g a b →
      ∀ i : ↥d.positiveMass,
      let j := counts d.marked i.val g (d.mesh.z a)
      0 < j →
      ∀ D : Band, D.lo = κ₀ / κ * d.mesh.z a → D.hi = κ₀ / κ * d.mesh.z b →
      let H := T / jetLoss d
      ∀ (α : Fin r.A) (k : Fin (batch G)),
      let c : Padded d ⊕ Coord n S := Sum.inl (Sum.inl i)
      let bg := WindowPrice.Test.scale s r.background
      ∀ᶠ M : ℕ in atTop, 1 ≤ M → ∀ l m : ℕ, max 1 (Fintype.card L) + M - 1 ≤ l →
        l < m → M ≤ v.resPrime.val ^ (m-l) →
        jet1559 r Z g j l m D H (r.value α k c) ≤
          WindowPrice.Test.read Z (bg + own α i T) ∧
        jet1559 r Z g j l m D H
            (literal r α k (fun t => if c = t then 1 else 0)).x ≤
          WindowPrice.Test.read Z (bg + allMarkers T)) :
    jetSupply d r κ₀ own allMarkers := by
  intro v κ hκ Z s T hs hT hU g a b hr i j hj B H N prec root hN hp hm ht α k c bg
  have scale : 0 < κ₀ / κ := div_pos hκ₀ hκ
  have ha : a ≤ d.mesh.N := hr.1.le.trans hr.2.1
  have low := d.mesh.positive.trans_le
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) ha (Nat.zero_le _))
  have high := d.mesh.increasing ha hr.2.1 hr.1
  let D : Band := ⟨κ₀ / κ * d.mesh.z a, κ₀ / κ * d.mesh.z b,
    mul_pos scale low, mul_lt_mul_of_pos_left high scale⟩
  let signal := literal r α k (fun t => if c = t then 1 else 0)
  let ok (_ : ℕ) (l m : ℕ) :=
    jet1559 r Z g j l m D H (r.value α k c) ≤
      WindowPrice.Test.read Z (bg + own α i T) ∧
    jet1559 r Z g j l m D H signal.x ≤ WindowPrice.Test.read Z (bg + allMarkers T)
  have many : ∀ᶠ M : ℕ in atTop, ∀ l m : ℕ, max 1 (Fintype.card L) + M - 1 ≤ l →
      l < m → M ≤ v.resPrime.val ^ (m-l) → ok M l m := by
    filter_upwards [eventually_ge_atTop 1,
      produce v κ hκ Z s T hs hT hU g a b hr i hj D rfl rfl α k] with M hM useM
    exact useM hM
  have hH : 0 ≤ H := div_nonneg hT (by unfold jetLoss; positivity)
  obtain ⟨M,l,m,_,_,_,_,_,_,_,_,_,_,_,_,both,e⟩ := request1781 d Z r hκ g j
    (order212 d i.val g (d.mesh.z a)) D hH N prec root hN hp hm ht
    (D.hi*H) (fun _ : L => 0) N (fun _ => prec) (fun _ _ => root) ok many
  exact ⟨(e _ (r.typed α k c)).le.trans both.1, (e signal.x signal.typed).le.trans both.2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1781
