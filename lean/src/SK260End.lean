import SK260Mean
import SK260Hom
import SK260Scale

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
attribute [local instance] Cone.costs
variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)
variable {X J : Type} {A : Env X} [Fintype X] [Nonempty X] [Fintype J]
  (R : WindowPrice.Mux E A J (Fin 2) 1)
local notation "ι₀" => algebraMap E (AlgebraicClosure E)
variable (D : PairData181)
local notation "U₀" => system196 D ι₀ (embedding196 E)
set_option maxHeartbeats 9000000


open scoped BigOperators

/-- A single uniformly sampled batch coordinate and assignment.
The left hand side is the mixed test multiplied by the batch size. -/
theorem pairedCharge260 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E))
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (hi : (R.win 0).d = 1) (hj : (R.win 1).d = 1)
    (hc₀ : (R.win 0).cut = Cut.full (p.tag l)) (hc₁ : (R.win 1).cut = Cut.full (p.tag l))
    (hb₀ : R.base 0 = expanded d z.1 z.2.2 p.κ₀ p.pos G)
    (hb₁ : R.base 1 = expanded d w.1 w.2.2 p.κ₀ p.pos G)
    (hp : R.page 0 0 = R.page 1 0)
    (input : (Fin (batch G) × (p.pkt a (.inl (.inl i))).Ω) ≃ X)
    (h₀ : ∀ k r, ((R.win 0).x (input (k,r)) : E) = z.2.1 (sample244 d p a i l k r))
    (h₁ : ∀ k r, ((R.win 1).x (input (k,r)) : E) = w.2.1 (sample244 d p a i l k r)) :
    (batch G : ℝ) * (∑ v ∈ V, v.place.weight * (R.cost (Z.coldLab v₀) 0 -
      Z.mean v p.κ₀ (fun s => R.cost (Z.thermalLab p.pos s) 0))) ≤
      currentCharge d p a i l + (p.tag l).mass * batch G * terminal259 q t := by
  let u := (p.tag l).mass / p.κ₀
  have hpos : 0 < u := div_pos (p.tag l).mass_pos p.pos
  have hpi := full260 R 0 (by rw [hc₀];rfl)
  have hpj := full260 R 1 (by rw [hc₁];rfl)
  obtain ⟨hq,hm,hwp,hrp⟩ := fees260 R 0 (p.tag l).mass_pos p.pos (q:=q) (m:=m)
    (by rw [hc₀];rfl) (by rw [hb₀];exact hz)
  obtain ⟨ht,hn,hwq,hrq⟩ := fees260 R 1 (p.tag l).mass_pos p.pos (q:=t) (m:=n)
    (by rw [hc₁];rfl) (by rw [hb₁];exact hw)
  have hc : ∀ (φ : E →+* ℂ) s, φ ((R.win 1).x s : E) = star (φ ((R.win 0).x s : E)) := by
    intro φ s
    obtain ⟨⟨k,r⟩,rfl⟩ := input.surjective s
    have hv : w.2.1 = partner φ z.2.1 := by rw [hφ φ,partner_involutive]
    rw [h₁,h₀,hv,partner_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  let Y := Real.sqrt (1+(rmsCap d p a i l)^2)
  have h := pairWindow260 R D Z v₀ V p.pos hi hj hpi hpj hp hc
    (mul_pos hpos hq) (mul_pos hpos ht) (mul_pos hpos hm) (mul_pos hpos hn)
    (floor244 d p a i l) hwp hwq hrp hrq (mean260 d p a i l R z.2.1 input h₀)
  rw [hom260 hpos hq ht hm hn] at h
  refine (mul_le_mul_of_nonneg_left h (batch_pos G).le).trans_eq ?_
  rw [charge244 d p a i l z w hu hne hφ hz hw]
  change _ = (p.tag l).mass * batch G * target259 q t m n Y + _
  have he : p.κ₀ * u = (p.tag l).mass := by unfold u; field_simp [p.pos.ne']
  rw [← mul_assoc p.κ₀, he, ← mul_assoc, mul_comm (batch G : ℝ) (p.tag l).mass, mul_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pairedCharge260
