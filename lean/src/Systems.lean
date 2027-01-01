import Decay
namespace Erdos366.Precision106
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β : Type}
open Erdos366.SameGate

open Erdos366.ImageGate Erdos366.AlignGate Erdos366.BillGate
open OAI.NumberTheory.Transcendence.Arith

/-- The full precision index may be uncountable, even at positive scale. -/
theorem model_sequence {F : Type} [Field F] [NumberField F] {place : FinPlace F}
    {κ : ℝ} (Z : ScaledModel place κ) :
    Tendsto (fun i : Z.ι => Z.b i.1) (Z.U : Filter Z.ι) atTop :=
  Z.tendsto_b.comp Z.tendsto_fst

section
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I : Sector} {m : Unit → ∀ i, G i →+ G i →+ G i}
    {x y : β → W.Val G} {v z : W.Val G} {t : Tree β Unit}

/-- Transfer the realization along the large-set equality of the old inputs.
This is the general-precision version of ImageGate.compare_inputs. -/
theorem cofinal_comparison {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    {h H : ℝ} (eq : ∀ n, ∀ᶠ i in u, x n i = y n i)
    (cov : Covers W I m x H t v)
    (comp : ∀ z, Realizes W I m x t z → W.At (up h) (v-z)) :
    Comparison W I m y t v h := by
  have back : ∀ n, ∀ᶠ i in u, y n i = x n i :=
    fun n => (eq n).mono fun _ e => e.symm
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := cov.2.1 ⟨d,hd⟩
    obtain ⟨b,hb,_⟩ := change_inputs eq ha
    exact ⟨b,hb⟩
  · intro b hb
    obtain ⟨a,ha,ea⟩ := change_inputs back hb
    apply (comp a ha).congr
    filter_upwards [ea] with i e
    exact congrArg (fun j => v i - j) e.symm
  · intro b b' hb hb' r
    obtain ⟨a,ha,ea⟩ := change_inputs back hb
    obtain ⟨a',ha',ea'⟩ := change_inputs back hb'
    apply (cov.2.2 a a' ha ha' r).congr
    filter_upwards [ea,ea'] with i e e'
    exact congrArg₂ (fun j k => j - k) e.symm e'.symm

end

section
variable {α : Type} {u : Ultrafilter α} {T : Series u}
  {X Y ι R : Type} [Fintype Y] [Nonempty Y]
  [Fintype ι] [DecidableEq ι] [Ring R] {U : Env X} {V : Env Y}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
  {f : ∀ i, P i → X} {k : ∀ i, Copy (Γ.A i) Y} {p : Path U V} {I : Sector}
  {x : β → X → Vec ι} {v : Y → Vec ι} {t : Tree β Unit} {G : ℕ} {r : Design}

theorem cofinal_read {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (basis : Vec ι ≃+ R)
    (sq : Same p f Γ k I (slack G) (cap t G) (fun _ : Unit => coordinates basis) r x t v)
    (Δ : Ctx T (fun i => (k i).V)) {s : ℝ}
    (bound : ∀ {L : α → Type} [∀ i, Finite (L i)] [∀ i, Ring (L i)] (φ : ∀ i, R →+* L i),
      let W := canonical Δ
      let w := sample Δ (fun i => (k i).top)
      let m : Unit → ∀ i, L i →+ L i →+ L i := fun _ _ => AddMonoidHom.mul
      let y := fun n => image W (backVal W p w) (reduced basis φ) (x n)
      Covers W I m y (s*cap t G) t (image W w (reduced basis φ) v) ∧
      ∀ z, Realizes W I m y t z → W.At (up (s*marker G)) (image W w (reduced basis φ) v - z)) :
    Through (canonical Δ) I t
      (fun n => sample Δ (fun i => basis ∘ x n ∘ f i ∘ (k i).run.back))
      (sample Δ (fun i => basis ∘ v ∘ (k i).top)) (s*marker G) := by
  intro L _ _ φ
  refine cofinal_comparison hd ?_ (bound φ).1 (bound φ).2
  intro n
  filter_upwards [sq] with i e
  funext w
  exact congrArg (fun y => φ i (basis (x n y)))
    (congrFun e.1.over (Internal.World.generic Δ i w))

end

section
open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} {α : Type} {u : Ultrafilter α} {T : Series u}
  {P : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
  {Y : Type} [Fintype Y] [Nonempty Y] {V : Env Y} {I : Sector}

variable {L : β → Set (Fin (batch G) → 𝓞 E)}
  {U : Env (Code L)} {r : Design}
  {p : Path U V} {v : Y → Vec (Fin (batch G) × Index E)}
  {t : Tree β Unit} {Γ : Ctx T P} {f : ∀ i, P i → Code L}

/-- For any layout, including one on enlarged alphabets. Join congruence
and the three price estimates on one copy at every constant scale. -/
theorem cofinal_charge [Fintype β] [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {d : α → ℝ} (hlim : Tendsto d (u : Filter α) atTop)
    (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (ht : Ordered I t) {a₀ : β → ℝ}
    (hx : Inputs U (Erdos366.ImageGate.inputs M L) a₀ t)
    (la : Layout I (slack G) (cap t G) (fun _ => coordinates (table A.pos A.delta (frame E)))
      r (Erdos366.ImageGate.inputs M L) t p v)
    (lc : Γ.Local (fun _ => U) f) (sup : Supplied Γ f (Erdos366.ImageGate.inputs M L) t)
    (z : AtZero Γ f ∨ Determines (Erdos366.ImageGate.inputs M L) t)
    (run : UniformOver p I (fun _ => coordinates (table A.pos A.delta (frame E))) r
      (Erdos366.ImageGate.inputs M L) t v Γ f D (finrank ℚ E) G) :
    Charged A M p I r t v Γ f D := by
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith)
  have hm : 0 ≤ marker G := by unfold marker; positivity
  have hH : 0 ≤ cap t G := by unfold cap; positivity
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  obtain ⟨k,sq,go⟩ := run
  refine ⟨k,sq,fun s hs => ?_⟩
  obtain ⟨Δ,c,w⟩ := go (fun _ => s) (.of_forall fun _ => hs)
  let basis := table A.pos A.delta (frame E)
  let a := sample Δ (fun i => f i ∘ (k i).run.back)
  have eq : (fun n => sample Δ (fun i => basis ∘ Erdos366.ImageGate.inputs M L n ∘ f i ∘ (k i).run.back)) =
      (fun n i w => transformed A M L n (a i w n)) := by
    funext n i w
    exact matrix_read (δ := A.delta) (M := M) A.pos (a i w) n
  have read : Through (canonical Δ) I t (fun n i w => transformed A M L n (a i w n))
      (sample Δ (fun i => basis ∘ v ∘ (k i).top)) (s*marker G) := by
    rw [← eq]
    intro R _ _ φ
    refine cofinal_read hlim basis sq Δ (s := s) ?_ φ
    intro Q _ _ ψ W point m x
    have cov := observed_covers ht hx (valid la hS hH ht hx).2.2 hs
      (c.2.2.2.2.2.2 s rfl z) (reduced basis ψ) m (ring_rule basis ψ)
    exact ⟨cov,fun _ hz => source_height hs hm cov hz⟩
  let B := table A.pos A.delta (frame E)
  obtain ⟨lit,priced⟩ := precision_rates hlim B finrank_pos A.pos hg hd hj hk ht hx la sq lc sup z hs c
  have rφ : ImageRates A D M I t v Γ f k Δ s := by
    intro R _ _ φ
    have fe : Erdos366.TapPrice.inputs (reduced B φ) (Erdos366.ImageGate.inputs M L) f =
        (fun n i w => φ i (transformed A M L n (f i w n))) := by
      funext n i w
      exact congrArg (φ i) (matrix_read (δ := A.delta) (M := M) A.pos (f i w) n)
    have rate := priced φ
    rw [fe] at rate
    exact rate
  exact ⟨Δ,c,fun C h => (w C h).1,read,place_read A read,lit,rφ,at_places A rφ⟩
end
section
open Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]

/-- Same design across all contexts of the raw letters and across all
precision systems with a divergent real parameter. -/
def AllSystems (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) :=
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let B := table A.pos A.delta (frame E)
  let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧
    ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
      [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (f : ∀ i, P i → Code L),
      Γ.Local (fun _ => U) f → AtZero Γ f →
      UniformOver p I F r x t v Γ f D (finrank ℚ E) G ∧
      ((∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) →
        Charged A M p I r t v Γ f D)

theorem upgrade_systems (A : Sites (𝓞 E) Z (batch G))
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {I : Sector} {t : Tree β Unit} {tag : β → Sector} {size : ℝ} {ok : Prop}
    (hg : 4 ≤ log G) (hd : depth t ≤ D) (hj : Centered (radius G) (rootSector t))
    (ht : Ordered I t) (tagged : labels tag t)
    (data : Billed A D M L I t tag size ok) :
    AllSystems A D M L I t tag size := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,run,_⟩ := data
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,?_⟩
  intro α u T P _ _ Γ f lc hz
  let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec a.val ij.1) ij.2
  obtain ⟨y,hy⟩ := finite_bounds g
  have hx := tagged_inputs tagged g hy
  have sup := supplied_from_zero hz g t
  have uni := (run Γ f lc sup).1
  refine ⟨uni,?_⟩
  rintro ⟨d,hlim⟩
  exact cofinal_charge hlim A M hg hd hj ht hx la lc sup (.inl hz) uni

theorem arbitrary_precision (E : Type) [Field E] [NumberField E] (D : ℕ) :
    ∃ K, Control E K ∧ ∀ C : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S →
    ∀ {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z (batch G)),
      (∀ σ : E →+* ℂ,
        ‖σ A.delta‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
      (a : β → ℝ),
    (∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)) →
    (∀ n, 0 ≤ a n) → (∀ n (b : ↥(L n)) j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ exp (a n)) →
    AllSystems A D M L I t tag
      (Erdos366.ShadowHeight.total a t + (nodes t + 1 : ℝ) * leafLoss G K +
        (nodes t:ℝ) * gateLoss G (finrank ℚ E) q K S + log K) := by
  obtain ⟨K,ck,all⟩ := arbitrary_bill E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl
  exact upgrade_systems A M L h.1.1 hd hj ord tags
    (h.2 S q hq ho A bd tag hd hj ord tags M L a hm ha hl)

end
end
end Erdos366.Precision106
set_option pp.maxSteps 500000
set_option pp.deepTerms true
#check Erdos366.Precision106.model_sequence
#print axioms Erdos366.Precision106.model_sequence
#check Erdos366.Precision106.cofinal_comparison
#print axioms Erdos366.Precision106.cofinal_comparison
#check Erdos366.Precision106.cofinal_read
#print axioms Erdos366.Precision106.cofinal_read
#check Erdos366.Precision106.cofinal_charge
#print axioms Erdos366.Precision106.cofinal_charge
#check Erdos366.Precision106.AllSystems
#print axioms Erdos366.Precision106.AllSystems
#check Erdos366.Precision106.upgrade_systems
#print axioms Erdos366.Precision106.upgrade_systems
#check Erdos366.Precision106.arbitrary_precision
#print axioms Erdos366.Precision106.arbitrary_precision
#print Erdos366.Precision106.AllSystems
