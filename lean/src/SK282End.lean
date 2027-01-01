import SK282Window
import SK282Mean
import SK282Scale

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



/-- One joint experiment on the original packet, using the common
assignment and one tap list. There is no outer sum of experiments. -/
theorem jointCharge282 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E))
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1) (hφ : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1)
    (hz : reciprocal d p z = (q,q+m)) (hw : reciprocal d p w = (t,t+n))
    (tap : WindowPrice.TapList (p.pkt a (.inl (.inl i))).Ω)
    (top : Fin 2 × Fin (batch G) → ℝ) :
    let R := solo282 d p a i l z w tap top
    (∑ v ∈ V, v.place.weight * (R.cost (Z.coldLab v₀) 0 -
      Z.mean v p.κ₀ (fun s => R.cost (Z.thermalLab p.pos s) 0))) ≤
      currentCharge d p a i l + (p.tag l).mass * batch G * terminal259 q t := by
  intro R
  have : Nonempty (Fin (batch G)) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp (batch_pos G))
  let u := (p.tag l).mass / p.κ₀
  have hpos : 0 < u := div_pos (p.tag l).mass_pos p.pos
  have hpi (k : Fin (batch G)) := full282 R (0,k) rfl
  have hpj (k : Fin (batch G)) := full282 R (1,k) rfl
  have h₁ (k : Fin (batch G)) :=
    fees282 R (0,k) (p.tag l).mass_pos p.pos (q:=q) (m:=m) rfl hz
  have h₂ (k : Fin (batch G)) :=
    fees282 R (1,k) (p.tag l).mass_pos p.pos (q:=t) (m:=n) rfl hw
  obtain ⟨k₀⟩ : Nonempty (Fin (batch G)) := inferInstance
  have hq := (h₁ k₀).1
  have hm := (h₁ k₀).2.1
  have ht := (h₂ k₀).1
  have hn := (h₂ k₀).2.1
  have hc : ∀ k (φ : E →+* ℂ) r, φ ((R.win (1,k)).x r : E) =
      star (φ ((R.win (0,k)).x r : E)) := by
    intro k φ r
    have hv : w.2.1 = partner φ z.2.1 := by rw [hφ φ,partner_involutive]
    dsimp only [R]
    rw [second282,first282,hv,partner_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  have h := batchWindow282 R D Z v₀ V p.pos (fun _ => rfl) (fun _ => rfl)
    hpi hpj (fun _ => rfl) hc (mul_pos hpos hq) (mul_pos hpos ht)
    (mul_pos hpos hm) (mul_pos hpos hn) (floor244 d p a i l)
    (fun k => (h₁ k).2.2.1) (fun k => (h₂ k).2.2.1)
    (fun k => (h₁ k).2.2.2) (fun k => (h₂ k).2.2.2) (mean282 d p a i l z w tap top)
  rw [hom260 hpos hq ht hm hn,Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [charge244 d p a i l z w hu hne hφ hz hw]
  have he : p.κ₀ * u = (p.tag l).mass := by unfold u; field_simp [p.pos.ne']
  let Y := Real.sqrt (1+(rmsCap d p a i l)^2)
  change _ = (p.tag l).mass * batch G * target259 q t m n Y + _
  conv_rhs => rw [← he]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.jointCharge282
