import SK284Stable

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω

/-- One rational twist works for the entire sequence of integer scales
at the embeddings where the actual pair is conjugate. -/
theorem majorOn284 (α : ℝ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∃ p : ℚ, 0 < p ∧ ∀ᶠ M : ℝ in atTop, ∀ (T : ℝ) (D : ℕ), 0 < D →
      let r := (D:ℝ)
      letI := Fintype.ofFinite (P.Assign r)
      let s := PowerPrice.extend (P.Assign r) (offset280 P α q t m n y) 0
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Algebra ℚ F]
        (R : Rig F (P.Assign r) P.Term),
        (∀ i k x, F.val.toRingHom (R.coeff i k x) = (P.rig ι₀ 1 T true r).coeff i k x) →
        ∀ (σ : F →+* ℂ) (z : Option ν[r] → ℂ),
          (∀ k : I, ∀ z,
      (σ.comp (algebraMap K F)) ((P.win (1,k)).x z : K) =
      star ((σ.comp (algebraMap K F)) ((P.win (0,k)).x z : K))) →
          (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) →
          ∃ g : (ν[r] → Bool) → P.Assign r → ℝ,
            (∀ e x, 0 ≤ g e x + 0) ∧
            (𝔼 e, 𝔼 x, g e x) ≤ bound280 P q t m n y D (σ.comp (algebraMap K F)) ∧
            ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom σ (twist279 σ z e)
              (wire250 R D (sheet279 (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F))) x k)‖^2) ≤ Real.exp (2*g e x) := by
  let h := q+t
  let H := h + (m+n)/(2*y)
  let W := H + m + n
  let A := W/(H+m)
  let B := W/(H+n)
  let d := H*W/((H+m)*(H+n))
  have hy' := zero_lt_one.trans_le hy
  have hh : 0 < h := add_pos hq ht
  have hH : 0 < H := add_pos hh (div_pos (add_pos hm hn) (by positivity))
  have hW : 0 < W := add_pos (add_pos hH hm) hn
  have hA : 0 < A := div_pos hW (add_pos hH hm)
  have hB : 0 < B := div_pos hW (add_pos hH hn)
  have hd : 0 < d := div_pos (mul_pos hH hW) (mul_pos (add_pos hH hm) (add_pos hH hn))
  obtain ⟨p,hpos,hp'⟩ := stable284 P hi hj hpi hpj hp hq ht hm hn hy
  refine ⟨p,hpos,?_⟩
  filter_upwards [hp'] with M hM
  intro T D hD r s F hF alg R he σ z hc hz
  let := Fintype.ofFinite (P.Assign r)
  have hr : 0 < r := Nat.cast_pos.mpr hD
  let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/D))/2
  have hs := slot280 P hD α M (div_pos (mul_pos hm hA) (pow_pos hy' 2))
    (div_pos (mul_pos hn hB) (pow_pos hy' 2)) (mul_pos hq hd) (mul_pos ht hd) z hz
  obtain ⟨τ,hτ⟩ := extend254 F σ
  rw [← hτ] at hc
  have hp (k : I) := hM T r F R he τ C z (hz none).le k
    (hs k).1 (hs k).2.1 (hs k).2.2.1 (hs k).2.2.2 (hc k)
  rw [← hτ]
  obtain ⟨g,hg,hm',hg'⟩ := joint279 P hr R D hD
    (fun _ => (0,none)) (fun _ => (0,none)) (fun _ => (p:F))
    α (τ.comp F.val.toRingHom) z s M (fun _ _ => rfl) hz (fun k => (hp k).1)
  let φ := (τ.comp F.val.toRingHom).comp (algebraMap K F)
  let f := fun (k : I) (x : P.Assign r) => samplePrice280 P k q t m n y φ (x.1 (P.page (0,k) 0))
  refine ⟨g,hg,pool280 D f g _ hm' ?_,hg'⟩
  intro x k
  exact rearrange254 ((hp k).2 x)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.majorOn284
