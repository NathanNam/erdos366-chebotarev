import AW78Link
import AW78Upper
import AW78Literals


namespace Erdos366.RawPacket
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
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β V P ι R : Type} [Fintype β] [Fintype V] [Fintype P] [DecidableEq P]
    [Fintype ι] [DecidableEq ι] [Ring R]
    {A : β → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {g : ∀ i, A i → Vec ι} {d : β → V → ℕ} {readout : ∀ i, Vec ι → Words k (d i)}
    {a TM S : ℝ} {t : Tree β Unit} {tag : β → Sector} {I : Sector}
    {B D e : ℕ} {s : P} {p m : P → ℕ} {loc : V → P} {ram f : V → ℕ}

/-- In the fresh product context at background scale one, with one
design before any limit system, and the same installation for all heights.
Only the link to the old term price requires a cofinal function. -/
theorem raw_packet (basis : Vec ι ≃+ R) (hS : 1 ≤ S) (hT : 0 ≤ TM)
    (ht : Ordered I t) (hl : labels tag t) (cover : ∀ i, occurs i t)
    (ha : 0 < a) (hb : a < 1)
    (hi : Centered a (rootSector t)) (hj : Leaves (fun J _ => Window a J) t)
    (hc : Codes g d readout) (parts : halves d t (localLength B D s loc ram m))
    (hB : 0 < B) (hp : ∀ i, 0 < p i)
    (degree : ∀ i, ∑ v with loc v = i, ram v * f v = e)
    (unram : ∀ v, loc v = s → ram v = 1)
    (hk : ∀ v, Fintype.card (k v) = p (loc v) ^ f v) :
    let H := 3^depth t * (TM/3)
    let F : Unit → Law ι := fun _ => Erdos366.QuotientTerm.coordinates basis
    let x := ports g
    let A₀ := background A tag
    let w := width B D s p m
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (L : Env Y) (path : Path A₀ L)
      (v : Y → Vec ι) (r : Design),
      Layout I S H F r x t path v ∧ L.Typed (rootSector t) v ∧
      ∀ {α : Type} {u : Ultrafilter α} (T : Series u),
        let Γ := Ctx.base T (X := fun _ => ∀ n, A n) (fun _ => A₀)
        Γ.price = 0 ∧ ∃ c : ∀ i, Copy (Γ.A i) Y,
          Same path (fun _ => id) Γ c I S H F r x t v ∧
          ∃ Δ, Estimate path Γ c x t v (fun _ => 1) H S (fun _ => id) Δ ∧
            let y := fun i => v ∘ (c i).top
            toll Δ y 0 = 0 ∧ ∀ h : ℝ, 0 ≤ h → h ≤ TM →
              Upper B (rootSector t) e w Δ y h ∧
              Link B Γ I basis x (fun _ => id) t Δ y h H S := by
  intro H F x A₀ w
  obtain ⟨a₀,hy⟩ := finite_bounds g
  have hx := tagged_inputs hl g hy
  have hz := visible cover hc
  have bd := packet_budget ha hb hi hj hc parts hB hp degree unram hk
  obtain ⟨Y,_,_,L,path,v,r,_,a',ty,_,_,_,_,launch⟩ := literal_tree basis hS hT ht hx
  refine ⟨Y,_,_,L,path,v,r,a',ty,?_⟩
  intro α u T Γ
  obtain ⟨zero,hf,_,sup⟩ := raw_floor T tag g t
  obtain ⟨c,sc,go⟩ := launch Γ (fun _ => id) hf sup
  obtain ⟨Δ,est,free,reads⟩ := go 1 zero_le_one
  refine ⟨zero,c,sc,Δ,est,free,?_⟩
  intro h hh hh'
  have hu := ((reads (.inr hz)).1 h hh (by simpa using hh')).1
  have hH : 0 ≤ H := by unfold H; positivity
  have hr : h * 3^depth t ≤ 3*H := by
    unfold H
    nlinarith [mul_le_mul_of_nonneg_right hh' (show (0:ℝ) ≤ 3^depth t by positivity)]
  exact ⟨scale_upper hB hh bd hu,link_at hB basis a' sc est.1 hS hH ht hx hf sup hz hh hr hu⟩

end
end Erdos366.RawPacket
