import SK285Ice
import SK284End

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


open scoped BigOperators
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)

/-- Project the uniform assignments first to the input tuple, then to
the page read by the first sensor. Neither projection changes its mean. -/
theorem offMean285 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) :
    offBound284 P q t m n y D φ =
      (D:ℝ) * (∑ k, 𝔼 x : X, offSample284 P k q t m n y φ x) +
      (Fintype.card (Fin 2 × I):ℝ)*(1+Real.log (Nat.card (P.Assign D))) := by
  let := Fintype.ofFinite (P.Assign D)
  let Y := P.Noise → Seed (D:ℝ)
  let : Fintype Y := Fintype.ofFinite _
  let e : P.Assign D ≃ (J → X) × Y := Equiv.refl _
  have hc : (Fintype.card (Fin 2 × I) : ℝ) * (1+Real.log (Nat.card (P.Assign D))) =
      ∑ _k : I, 2 * (1+Real.log (Nat.card (P.Assign D))) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  rw [hc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let f := offSample284 P k q t m n y φ
  have h : (𝔼 x : P.Assign D, f (x.1 (P.page (0,k) 0))) = 𝔼 x : X, f x := by
    refine (split226 e (fun v => f (v (P.page (0,k) 0)))).trans ?_
    exact split226 (Equiv.piSplitAt (P.page (0,k) 0) (fun _ => X)) f
  exact congrArg (fun a : ℝ => (D:ℝ) * a + 2*(1+Real.log (Nat.card (P.Assign D)))) h


open Finset PowerPrice Asymptotic
attribute [local instance] Cone.costs
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
variable (d : PairData181)
local notation "U₀" => system196 d ι₀ (embedding196 K)
variable (pairedAt : (K →+* ℂ) → Prop)

def sample285 (k : I) (q t m n y : ℝ) (φ : K →+* ℂ) (x : X) : ℝ :=
  if pairedAt φ then samplePrice280 P k q t m n y φ x else offSample284 P k q t m n y φ x

def average285 (κ q t m n y : ℝ) (φ : K →+* ℂ) : ℝ :=
  κ * ∑ k, 𝔼 x : X, sample285 P pairedAt k q t m n y φ x

omit [NumberField K] in
theorem projection285 (q t m n y : ℝ) (D : ℕ) (φ : K →+* ℂ) :
    bound284 P pairedAt q t m n y D φ =
      (D:ℝ) * (∑ k, 𝔼 x : X, sample285 P pairedAt k q t m n y φ x) +
      (Fintype.card (Fin 2 × I):ℝ)*(1+Real.log (Nat.card (P.Assign D))) := by
  by_cases h : pairedAt φ
  · simpa only [bound284,sample285,ite_eq_left h] using boundMean281 P q t m n y D φ
  · simpa only [bound284,sample285,ite_eq_right h] using offMean285 P q t m n y D φ

theorem arch285 (Z : Gauss.Zoom U₀) (κ q t m n y : ℝ) (φ : K →+* ℂ) :
    (Asymptotic.mk Z.U fun j : Z.I => κ / (Z.b j:ℝ) * bound284 P pairedAt q t m n y (Z.b j) φ) =
      Asymptotic.const Z.U (average285 P pairedAt κ q t m n y φ) := by
  rw [mk_eq_const]
  have h := (((rate251 P).comp tendsto_natCast_atTop_atTop).comp Z.tendsto_b).const_mul κ
  rw [mul_zero] at h
  have ha := h.const_add (average285 P pairedAt κ q t m n y φ)
  rw [add_zero] at ha
  refine ha.congr (fun j => ?_)
  have hb := Z.b_pos_real j
  simp only [Function.comp_apply,projection285,average285]
  field_simp

def β285 (α κ q t m n y : ℝ) (φ : K →+* ℂ) (i : Fin 2 × I) (j : Fin 2) : ℝ :=
  κ * offset284 P pairedAt α q t m n y φ i (j,none)

omit [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [NumberField K] in
theorem score285 (T α κ q t m n y : ℝ) (φ : K →+* ℂ) :
    numerator280 P T κ (offset284 P pairedAt α q t m n y φ) =
      P.score 1 T 0 (β285 P pairedAt α κ q t m n y φ) := by
  funext i k
  have he : offset284 P pairedAt α q t m n y φ i k =
      offset284 P pairedAt α q t m n y φ i (k.1,none) := by
    unfold offset284
    split <;> rfl
  simp only [numerator280, WindowPrice.Mux.score, Pi.zero_apply,
    ite_self, sub_zero, add_zero, β285]
  rw [he, add_assoc]

def gain285 (α κ q t m n y : ℝ) (φ : K →+* ℂ) : ℝ :=
  ∑ i, P.weight i * ∑ j : Fin 2, Sensor.prob (P.base i) j * β285 P pairedAt α κ q t m n y φ i j

def price285 (T α κ q t m n y : ℝ) (φ : K →+* ℂ) (D : ℕ) : ℝ :=
  let R := P.rig ι₀ 1 T true D
  κ / D * bound284 P pairedAt q t m n y D φ +
    (R.cold U₀ (wt (numerator280 P T κ (offset284 P pairedAt α q t m n y φ)) D)
      - R.cold U₀ (wt (P.score 1 T 0 0) D))

/-- The limit at a single base embedding includes the shift chosen there. -/
theorem local285 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) (α κ q t m n y : ℝ) (φ : K →+* ℂ) :
    Tracks (fun T => Asymptotic.mk Z.U fun j : Z.I =>
      price285 P d pairedAt T α κ q t m n y φ (Z.b j))
      (average285 P pairedAt κ q t m n y φ - gain285 P pairedAt α κ q t m n y φ) := by
  intro ε hε
  have hs := (shared196 d K).1
  filter_upwards [difference258 Z P hs v₀ (β285 P pairedAt α κ q t m n y φ) ε hε] with T hT
  simp only [price285,score285]
  rw [mk_add,arch285,mk_sub,Near,map_sub]
  change Near (_ - _) (-gain285 P pairedAt α κ q t m n y φ) ε at hT
  rw [Near,map_neg] at hT
  unfold WindowPrice.Mux.frozen PowerPrice.frozen at hT
  convert hT using 2
  abel

def net285 (α κ q t m n y : ℝ) : ℝ :=
  𝔼 φ : K →+* ℂ, (average285 P pairedAt κ q t m n y φ - gain285 P pairedAt α κ q t m n y φ)

theorem limit285 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) (α κ q t m n y : ℝ) :
    Tracks (fun T => Asymptotic.mk Z.U fun j : Z.I =>
      budget284 P d pairedAt T α κ q t m n y (Z.b j))
      (net285 P pairedAt α κ q t m n y) :=
  tracksMean285 (fun φ T j => price285 P d pairedAt T α κ q t m n y φ (Z.b j))
    (fun φ => average285 P pairedAt κ q t m n y φ - gain285 P pairedAt α κ q t m n y φ)
    (fun φ => local285 P d pairedAt Z v₀ α κ q t m n y φ)

variable [DecidableEq I]
/-- A trial estimate using the paired branch at some of the places only. -/
theorem sensor285 (Z : Gauss.Zoom U₀) (v₀ : FinPlace K) {α κ : ℝ} (hk : 0 < κ)
    (hinv : ∀ τ σ : K →+* ℂ, (∀ x, ‖τ x‖ = ‖σ x‖) → pairedAt τ = pairedAt σ)
    (hi : ∀ k : I, (P.win (0,k)).d = 1) (hj : ∀ k : I, (P.win (1,k)).d = 1)
    (hpi : ∀ k : I, Fintype.card (P.Piece (0,k)) = 1)
    (hpj : ∀ k : I, Fintype.card (P.Piece (1,k)) = 1)
    (hp : ∀ k : I, P.page (0,k) 0 = P.page (1,k) 0)
    (hc : ∀ φ : K →+* ℂ, pairedAt φ → ∀ (k : I) z,
      φ ((P.win (1,k)).x z : K) = star (φ ((P.win (0,k)).x z : K)))
    {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ (V : Finset (FinPlace K))
      (g : ∀ v, Z.Z v κ → ℝ),
    (∀ v ∈ V, Mean.Bdd (g v)) →
    (∀ v ∈ V, ∀ z, const Z.U (g v z) ≤
      frozen Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) -
      warm Z (fun n => P.rig ι₀ 1 T true n) (P.score 1 T 0 0) z) →
    (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      net285 P pairedAt α κ q t m n y + ε +
        κ * ∑ i, P.weight i * lossRate α := by
  intro ε hε
  filter_upwards [sensor210 P d Z v₀, limit285 P d pairedAt Z v₀ α κ q t m n y ε hε,
    varying284 P d pairedAt α κ hinv hi hj hpi hpj hp hc hq ht hm hn hy] with T hs hl hd
  intro V g hb hg
  exact hs V α κ hk g hb hg (fun _ D => budget284 P d pairedAt T α κ q t m n y D) _
    (fun _ _ => hl.upper) (fun δ hδ D hD => hd δ hδ.le D hD)



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offMean285
#print axioms Erdos366.Skeleton.Neutral.sample285
#print axioms Erdos366.Skeleton.Neutral.average285
#print axioms Erdos366.Skeleton.Neutral.projection285
#print axioms Erdos366.Skeleton.Neutral.arch285
#print axioms Erdos366.Skeleton.Neutral.β285
#print axioms Erdos366.Skeleton.Neutral.score285
#print axioms Erdos366.Skeleton.Neutral.gain285
#print axioms Erdos366.Skeleton.Neutral.price285
#print axioms Erdos366.Skeleton.Neutral.local285
#print axioms Erdos366.Skeleton.Neutral.net285
#print axioms Erdos366.Skeleton.Neutral.limit285
#print axioms Erdos366.Skeleton.Neutral.sensor285
