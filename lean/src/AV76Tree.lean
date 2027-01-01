import AV76Price
import AV76Mass
import AV76Root


namespace Erdos366.Literal
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {X Y ι β δ α : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype ι] [DecidableEq ι] {A : Env X} {B : Env Y} {p : Path A B}
    {I : Sector} {H S s h : ℝ} {t : Tree β δ} {F : δ → Law ι} {x : β → X → Vec ι}
    {v : Y → Vec ι} {r : Design} {a₀ : β → ℝ}
    {u : Ultrafilter α} {T : Series u} {P : α → Type} [∀ i, Fintype (P i)]
    [∀ i, Nonempty (P i)] {Γ : Ctx T P} {f : ∀ i, P i → X}
    {k : ∀ i, Copy (Γ.A i) Y} {Δ : Ctx T (fun i => (k i).V)}

/-- One choice of shadow and modulus. The literal upper estimate is
independent of cofinality. The comparison to a uniquely evaluated term
then uses a cofinal sequence. -/
theorem literal_tree {R : Type} [Ring R] {t : Tree β Unit} {b : ℝ}
    (e : Vec ι ≃+ R) (hS : 1 ≤ S) (hb : 0 ≤ b)
    (ht : Ordered I t) (hx : Inputs A x a₀ t) :
    let H := 3^depth t * (b/3)
    let F : Unit → Law ι := fun _ => Erdos366.QuotientTerm.coordinates e
    let V := sizeCost S F a₀ t
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (B : Env Y) (p : Path A B)
      (v : Y → Vec ι) (r : Design) (n : ℕ),
      Layout I S H F r x t p v ∧ B.Typed (rootSector t) v ∧
      (∀ y, Bound V (v y)) ∧ 2 ≤ modulus n ∧ (modulus n : ℝ) ≤ 4 * Real.exp V ∧
      (∀ y, decode (encode ι n (v y)) = v y) ∧
      ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (f : ∀ i, P i → X),
        Γ.Local (fun _ => A) f → Supplied Γ f x t →
        ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I S H F r x t v ∧
        ∀ s : ℝ, 0 ≤ s → ∃ Δ, Estimate p Γ k x t v (fun _ => s) H S f Δ ∧
          let y := fun i => v ∘ (k i).top
          (raise Δ 0 y).price - Δ.price = 0 ∧
          ((AtZero Γ f ∨ Determines x t) →
            (∀ h : ℝ, 0 ≤ h → h ≤ s*b →
              (raise Δ h y).price - Δ.price ≤ Asymptotic.const u (h * weightSum x t) ∧
              ∀ {U : Type} (ρ : ∀ _ : α, Vec ι → U),
                0 ≤ (raise Δ h (fun i => ρ i ∘ y i)).price - Δ.price ∧
                (raise Δ h (fun i => ρ i ∘ y i)).price - Δ.price ≤
                  (raise Δ h y).price - Δ.price) ∧
            ∀ {d : α → ℝ}, Tendsto d (u : Filter α) atTop → ∀ q : Menu T P (s*b),
              ∃ w : Asymptotic u,
                (∀ w', Quote Γ I (rules α F n) (inputs (reduction α ι n) x f) t q w' ↔ w' = w) ∧
                |charge q Δ (fun i => (k i).run.back) y - w| ≤
                  error u ι t (fun _ => s) H S) := by
  intro H F V
  obtain ⟨Y,_,_,B,p,v,r,_,a,ty,bnd,_,all⟩ := fixed_cuts e hS (show 0 ≤ b/3 by positivity) ht hx
  obtain ⟨n,lo,hi,hv⟩ := choose_modulus (size_nonneg F hS hx) bnd
  refine ⟨Y,_,_,B,p,v,r,n,a,ty,bnd,lo,hi,recover_table hv,?_⟩
  intro α u T P _ _ Γ f hf g
  obtain ⟨k,hk,launch⟩ := (all Γ f hf g).1
  refine ⟨k,hk,?_⟩
  intro s hs
  obtain ⟨Δ,q⟩ := launch (fun _ => s) (.of_forall fun _ => hs)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨Δ,q,price_zero hk q.1 hS hH ht hx hs,?_⟩
  intro z
  constructor
  · intro h hh hd
    refine ⟨?_,fun ρ => image_bounds Δ h (fun i => v ∘ (k i).top) ρ⟩
    rw [← weighted_cost]
    exact literal_bound a hk q.1 hS hH ht hx hf (z.elim id (recover g)) hs hh
      (reach hs hb hd) hv
  · intro d hd menu
    have he : s*b * 3^depth t ≤ 3*(s*H) := le_of_eq (by unfold H; ring)
    exact term_price a hk q.1 hS hH ht hx hf g z hs (mul_nonneg hs hb) he hv hd menu

end
end Erdos366.Literal
