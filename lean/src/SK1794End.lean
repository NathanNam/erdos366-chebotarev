import SK1794Depth
import SK1792End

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


open Global366.GainLink.Packet Erdos366.QuotientTerm Erdos366.RawPacket Set
open scoped NumberField
set_option maxHeartbeats 560000
set_option maxRecDepth 12000
omit [IsGalois ℚ E]

theorem cover1794 (p : Plan d G) (hc : currentBands d p)
    (t : Tree L Unit) (sep : Erdos366.SameGate.Separate t) (all : ∀ l, occurs l t)
    (i : ↥d.positiveMass) (g : Gal(E/ℚ)) (a b : ℕ) (hr : markRun d g a b)
    {κ : ℝ} (hκ : 0 < κ) (D : Band)
    (dl : D.lo = p.κ₀ / κ * d.mesh.z a) (dh : D.hi = p.κ₀ / κ * d.mesh.z b) :
    ∃ (w : L → ℕ) (B : L → Band),
      counts d.marked i.val g (d.mesh.z a) ≤ Erdos366.CoordinateGate.total w t ∧
      Erdos366.CoordinateGate.total w t ≤ max 1 (Fintype.card L) ∧
      ∀ l, 0 < w l →
        ((∃ J : Band, (l,g,J) ∈ p.current i ∧ (B l).lo = p.κ₀ * J.lo ∧
            (B l).hi = p.κ₀ * J.hi) ∧
          Icc (D.lo*κ) (D.hi*κ) ⊆ Icc (B l).lo (B l).hi) ∧ w l = 1 := by
  let w := fun l => Global366.SlotEnergy.indicator d.marked i.val l g (d.mesh.z a)
  refine ⟨w,?_⟩
  refine setCover1582 w t sep all
    (fun l B => (∃ J : Band, (l,g,J) ∈ p.current i ∧ B.lo = p.κ₀ * J.lo ∧ B.hi = p.κ₀ * J.hi) ∧
      Icc (D.lo*κ) (D.hi*κ) ⊆ Icc B.lo B.hi) _ le_rfl ?_ ?_
  · intro l
    unfold w Global366.SlotEnergy.indicator
    split <;> simp
  intro l hl
  have hm : d.marked i.val l g (d.mesh.z a) := by
    by_contra hn
    simp [w,Global366.SlotEnergy.indicator,hn] at hl
  obtain ⟨J,hJ,low,high⟩ := covering1792 d i g a b hr p hc l hm
  refine ⟨⟨p.κ₀ * J.lo,p.κ₀ * J.hi,mul_pos p.pos J.pos,mul_lt_mul_of_pos_left J.lt p.pos⟩,
    ⟨J,hJ,rfl,rfl⟩,?_⟩
  have scale (z : ℝ) : p.κ₀ / κ * z * κ = p.κ₀ * z := by field_simp
  rw [dl,dh,scale,scale]
  exact Icc_subset_Icc (mul_le_mul_of_nonneg_left low p.pos.le)
    (mul_le_mul_of_nonneg_left high p.pos.le)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cover1794
