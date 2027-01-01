import SK261Actual
import SK261Radii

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


open Finset PowerPrice
open scoped BigOperators
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000


def cost261 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E)) (z w : L × Gal(E/ℚ) × Band) (k : Fin (batch G)) (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 → ℝ) : ℝ :=
  let R := solo261 d p a i l z w k tap top
  ∑ v ∈ V, v.place.weight * (R.cost (Z.coldLab v₀) 0 -
    Z.mean v p.κ₀ (fun s => R.cost (Z.thermalLab p.pos s) 0))

theorem single261 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E)) (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ} (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (k : Fin (batch G)) (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω) (top : Fin 2 → ℝ) :
    cost261 d p a i l D Z v₀ V z w k tap top ≤
      (p.tag l).mass * (target259 q t m n (rad261 d p a i l z.2.1 k) + terminal259 q t) := by
  let R := solo261 d p a i l z w k tap top
  let u := (p.tag l).mass / p.κ₀
  have hpos : 0 < u := div_pos (p.tag l).mass_pos p.pos
  have hpi := full260 R 0 rfl
  have hpj := full260 R 1 rfl
  obtain ⟨hq,hm,hwp,hrp⟩ := fees260 R 0 (p.tag l).mass_pos p.pos (q:=q) (m:=m) rfl hz
  obtain ⟨ht,hn,hwq,hrq⟩ := fees260 R 1 (p.tag l).mass_pos p.pos (q:=t) (m:=n) rfl hw
  have hc : ∀ (φ : E →+* ℂ) s, φ ((R.win 1).x s : E) = star (φ ((R.win 0).x s : E)) := by
    intro φ s
    have hv : w.2.1 = partner φ z.2.1 := by rw [hφ φ,partner_involutive]
    dsimp only [R]
    rw [second261,first261,hv,partner_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  have hE : (𝔼 φ : E →+* ℂ, 𝔼 s, ‖φ ((R.win 0).x s : E)‖^2) + 1 ≤
      (rad261 d p a i l z.2.1 k)^2 := by
    simp only [exact261, R, first261, le_refl]
  have h := pairWindow260 R D Z v₀ V p.pos rfl rfl hpi hpj rfl hc
    (mul_pos hpos hq) (mul_pos hpos ht) (mul_pos hpos hm) (mul_pos hpos hn)
    (bottom261 d p a i l z.2.1 k) hwp hwq hrp hrq hE
  have he : p.κ₀ * u = (p.tag l).mass := by unfold u; field_simp [p.pos.ne']
  rw [hom260 hpos hq ht hm hn, ← mul_assoc, he] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost261
#print axioms Erdos366.Skeleton.Neutral.single261
