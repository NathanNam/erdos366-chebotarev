import CJ76Final
namespace Erdos366.ReadingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

open Erdos366.Projection Erdos366.BillGate

/-- One actual ordinary request represents a reading, even after extending
the assignment to accommodate whatever other readings occur in the list. -/
def Represents (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (r : Reading Γ) (a : Request T Q) : Prop :=
  ∀ {D : α → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Ξ : Ctx T D} {l : ∀ i, D i → Q i}, Δ.Ext Ξ l → ∀ b : Request T D,
    r.holds Ξ (fun i => j i ∘ l i) b → EqualPrice Ξ (along l a) b

theorem old_request (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (a : Request T P) :
    Represents Δ j (ordinary Γ a) (along j a) := by
  intro D _ _ Ξ l _ b w
  change b = along (fun i => j i ∘ l i) a at w
  subst b
  unfold EqualPrice
  intros
  rfl

theorem tree_request {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {β δ : Type} {t : Tree β δ} {I : Sector} {h : ℝ}
    {z : β → ∀ i, P i → G i} {y : ∀ i, Q i → G i}
    {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i)
    (ty : Δ.Typed (rootSector t) y) (w : Matches Δ I m (pull z j) t h y)
    (a : Test T G (rootSector t) h) :
    Represents Δ j (inspectTerm (treeFormula hd ht hz m) a) (point a y) := by
  intro D _ _ Ξ l e b hb
  obtain ⟨v,hv,rfl⟩ := hb
  change Stable Ξ I m (pull z (fun i => j i ∘ l i)) t v at hv
  exact project_price a (ty.ext e) hv.1.1 (w e v hv)

theorem represent_joint {rows : List (Reading Γ)} {out : List (Request T Q)}
    {req : List (Request T D)} (e : Δ.Ext Ξ l)
    (w : List.Forall₂ (Represents (Γ := Γ) Δ j) rows out)
    (v : Joint rows Ξ (fun i => j i ∘ l i) req) :
    List.Forall₂ (EqualPrice Ξ) (out.map (along l)) req := by
  unfold Joint at v
  induction w generalizing req with
  | nil => cases v; exact .nil
  | cons h _ ih =>
    cases v with
    | cons hv rest => exact .cons (h e _ hv) (ih rest)

theorem realized_price {rows : List (Reading Γ)} {out : List (Request T Q)}
    {b : Asymptotic u}
    (w : List.Forall₂ (Represents (Γ := Γ) Δ j) rows out)
    (a : Bill rows Δ j b) :
    sequential out Δ (fun _ => id) = b := by
  obtain ⟨R,_,_,Ω,k,c,q,p,y,rfl⟩ := a
  have eq := joint_price (represent_joint (extends_free p) w y) Ω.ext_refl
  rw [read_along] at eq
  exact (preserved_list p out).symm.trans eq

def Substitution {β : Type} (D₀ e G : ℕ) (t : Tree β Unit) (s : ℝ)
    (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) :=
  ∀ (rows : List (Reading Γ)) (out : List (Request T Q)),
    List.Forall₂ (Represents (Γ := Γ) Δ j) rows out →
    Bill rows Δ j (sequential out Δ (fun _ => id)) ∧
      ∀ b, Bill rows Γ (fun _ => id) b →
        Tally D₀ e G t s (sequential out Δ (fun _ => id) - b)

theorem replace_all {β : Type} {D₀ e G : ℕ} {t : Tree β Unit} {s : ℝ}
    (w : ListsAt D₀ e G t s Γ Δ j) : Substitution D₀ e G t s Γ Δ j := by
  intro rows out r
  obtain ⟨_,⟨c,hc,_⟩,a⟩ := w.1 rows
  rw [realized_price r hc]
  exact ⟨hc,fun b hb => a b c hb hc⟩

/-- The lower tap of a source bounded probe is unnecessary for this use. -/
def rawTest {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I : Sector} {h : ℝ} (a : Raw T G)
    (upper : Internal.Probe.mk I a ≤ (Probe.tap (up h) : Probe T I G)) : Test T G I h :=
  ⟨G,fun i => AddMonoidHom.id (G i),a,upper⟩

end
end Erdos366.ReadingGate

namespace Erdos366.ReadingGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 880000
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


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)

/-- Finite shadow on the original arithmetic hypotheses, now also
controlling whole evaluated lists on the same copy at every scale. -/
theorem reading_substitution (E : Type) [Field E] [NumberField E] (D : ℕ) :
    ∃ K, Control E K ∧ ∀ C : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S → log q ≤ 2*(log G)^3 →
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
    let size := Erdos366.ShadowHeight.total a t +
      lossFactor (nodes t) (finrank ℚ E) K S * (log G)^5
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
        (∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) →
        ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I (slack G) (cap t G) F r x t v ∧
          ∀ s : ℝ, 0 ≤ s → ∃ Δ : Ctx T (fun i => (k i).V),
            Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ ∧
            ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) ∧
            Within p Γ k Δ (fun _ => s) t G C ∧
            (0 < s →
              let m := (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-C)
              let z := netCost p Γ (fun _ => s) Δ
              (0 ≤ Asymptotic.st z / s ∧ Asymptotic.st z / s ≤ m) ∧
                ∀ l : List (Request T P), |Asymptotic.st (change Γ k Δ l) / s| ≤ m) ∧
            ListsAt D (finrank ℚ E) G t s Γ Δ (fun i => (k i).run.back) ∧
            Substitution D (finrank ℚ E) G t s Γ Δ (fun i => (k i).run.back) ∧
            (∀ {L' : α → Type} [∀ i, Finite (L' i)] [∀ i, Ring (L' i)]
              (φq : ∀ i, Extension (batch G) A.delta →+* L' i) (h : ℝ), 0 ≤ h → h ≤ s*marker G →
              ∀ a : Test T L' (rootSector t) h,
              ∃ u : Reading Γ,
                Represents Δ (fun i => (k i).run.back) u
                  (point a (output (reduced B φq) v k)) ∧
                ∀ {R : α → Type} [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
                  (Ξ : Ctx T R) (j : ∀ i, R i → P i) (b : Request T R),
                u.holds Ξ j b ↔ ∃ y, Stable Ξ I (fun _ _ => AddMonoidHom.mul)
                    (pull (Erdos366.TapPrice.inputs (reduced B φq) x f) j) t y ∧
                  b = point a y) ∧
            let W := canonical Δ
            let a₀ := sample Δ (fun i => f i ∘ (k i).run.back)
            let z := sample Δ (fun i => B ∘ v ∘ (k i).top)
            Through W I t (fun n i w => transformed A M L n (a₀ i w n)) z (s*marker G) := by
  obtain ⟨K,ck,all⟩ := Erdos366.ReadingGate.reading_cost E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl size U x B F
  obtain ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,apply⟩ :=
    h.2 S q hq ho small A bd tag hd hj ord tags M L a hm ha hl
  refine ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,?_⟩
  intro α u T P fp np Γ f loc hz div
  obtain ⟨k,same,run⟩ := apply Γ f loc hz div
  refine ⟨k,same,fun s hs => ?_⟩
  obtain ⟨Δ,est,zero,within,reported,ls,cong⟩ := run s hs
  refine ⟨Δ,est,zero,within,reported,ls,replace_all ls,?_,cong⟩
  intro L' _ _ φq h₀ ha hb a
  obtain ⟨d,diverges⟩ := div
  let g := fun l (b : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec b.val ij.1) ij.2
  obtain ⟨y,hy⟩ := finite_bounds g
  have hx := tagged_inputs tags g hy
  have sup := supplied_from_zero hz g t
  have hG : 4 ≤ log G := h.1.1
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith only [hG])
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  have hlimit : h₀ * 3^depth t ≤ 3 * (s * cap t G) := by
    unfold cap
    have hh := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 3^depth t by positivity)
    have nn := mul_nonneg ha (show (0:ℝ) ≤ 3^depth t by positivity)
    nlinarith only [hh,nn]
  let mult : Unit → ∀ i, L' i →+ L' i →+ L' i := fun _ _ => AddMonoidHom.mul
  have matchQ : Matches Δ I mult
      (pull (Erdos366.TapPrice.inputs (reduced B φq) x f) (fun i => (k i).run.back))
      t h₀ (output (reduced B φq) v k) :=
    match_shadow layout same est.1 hS hH ord hx hz hs ha hlimit (ring_rule B φq)
  have stocks := supplied_inputs hx loc sup (reduced B φq)
  have typ := (installed same ord hx hS hH (.of_forall fun _ => hs) est.1).1
  have ty : Δ.Typed (rootSector t) (output (reduced B φq) v k) :=
    typ.mono fun i hi _ _ e => congrArg (reduced B φq i) (hi e)
  refine ⟨inspectTerm (treeFormula diverges ord stocks mult) a,
    tree_request diverges ord stocks mult ty matchQ a,?_⟩
  intros
  rfl

end
end Erdos366.ReadingGate

#print axioms Erdos366.ReadingGate.Represents
#print axioms Erdos366.ReadingGate.old_request
#print axioms Erdos366.ReadingGate.tree_request
#print axioms Erdos366.ReadingGate.represent_joint
#print axioms Erdos366.ReadingGate.realized_price
#print axioms Erdos366.ReadingGate.Substitution
#print axioms Erdos366.ReadingGate.replace_all
#print axioms Erdos366.ReadingGate.rawTest
#print axioms Erdos366.ReadingGate.reading_substitution
