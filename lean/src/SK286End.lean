import SK286Sample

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


section Window
open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I] [Nonempty I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
open Asymptotic
variable (pairedAt : (K →+* ℂ) → Prop)


/-- A genuine cold minus warm inequality, without an additional tolerance. -/
theorem batchWindow286 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) (V : Finset (FinPlace K))
    {κ : ℝ} (hk : 0 < κ)
    (hinv : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → pairedAt τ = pairedAt σ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ φ : K →+* ℂ, pairedAt φ → ∀ (k : I) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hw₀ : ∀ k, P.weight (0,k) = q+m) (hw₁ : ∀ k, P.weight (1,k) = t+n)
    (hr₀ : ∀ k, Sensor.ratio (P.base (0,k)) = q/(q+m))
    (hr₁ : ∀ k, Sensor.ratio (P.base (1,k)) = t/(t+n))
    (hB : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (1,k)).x x : K)‖^2) + 1 ≤ y^2)
    (hA : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (0,k)).x x : K)‖^2) + 1 ≤ y^2) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      κ * (Fintype.card I * (𝔼 φ, (target286 (pairedAt φ) q t m n y + terminal259 q t))) := by
  have hd : ∀ i, (P.win i).d = 1 := by
    rintro ⟨i,k⟩
    fin_cases i
    · exact hi k
    · exact hj k
  refine pass260 Z P (shared196 d K).1 v₀ V hk hd _ ?_
  intro ε hε
  obtain ⟨α,hα⟩ := fade259 κ (Fintype.card I * (q+t+m+n)) (half_pos hε)
  filter_upwards [sensor285 P d pairedAt Z v₀ (α:=α) hk hinv hi hj hpi hpj hp hc hq ht hm hn hy
    (ε/2) (half_pos hε)] with T hT
  intro g hb hg
  refine (hT V g hb hg).trans ?_
  have he := estimate286 P pairedAt (α:=α) hk hq ht hm hn hy hw₀ hw₁ hr₀ hr₁ hc hA hB
  linarith only [hα,he]

end Window
section Actual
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
theorem jointCharge286 (Z : Gauss.Zoom U₀) (v₀ : FinPlace E) (V : Finset (FinPlace E))
    (z w : L × Gal(E/ℚ) × Band) {q t m n : ℝ}
    (hu : (p.current i).filter (fun r => r.1 = l) = {z,w})
    (hne : z.2.1 ≠ w.2.1)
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
  have hc : ∀ φ : E →+* ℂ, z.2.1 = partner φ w.2.1 → ∀ k r, φ ((R.win (1,k)).x r : E) =
      star (φ ((R.win (0,k)).x r : E)) := by
    intro φ hφ k r
    have hv : w.2.1 = partner φ z.2.1 := by rw [hφ,partner_involutive]
    dsimp only [R]
    rw [second282,first282,hv,partner_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  have h := batchWindow286 R D (fun φ => z.2.1 = partner φ w.2.1) Z v₀ V p.pos
    (labels284 z.2.1 w.2.1) (fun _ => rfl) (fun _ => rfl)
    hpi hpj (fun _ => rfl) hc (mul_pos hpos hq) (mul_pos hpos ht)
    (mul_pos hpos hm) (mul_pos hpos hn) (floor244 d p a i l)
    (fun k => (h₁ k).2.2.1) (fun k => (h₂ k).2.2.1)
    (fun k => (h₁ k).2.2.2) (fun k => (h₂ k).2.2.2) (other286 d p a i l z w tap top) (mean282 d p a i l z w tap top)
  simp only [hom286 _ hpos hq ht hm hn,← mul_expect,Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [charge286 d p a i l z w hu hne hz hw]
  have he : p.κ₀ * u = (p.tag l).mass := by unfold u; field_simp [p.pos.ne']
  let Y := Real.sqrt (1+(rmsCap d p a i l)^2)
  change _ = (p.tag l).mass * batch G * (𝔼 φ, target286 (z.2.1 = partner φ w.2.1) q t m n Y) + _
  rw [expect_add_distrib,Fintype.expect_const]
  conv_rhs => rw [← he]
  ring

end Actual

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.batchWindow286
#print axioms Erdos366.Skeleton.Neutral.jointCharge286
