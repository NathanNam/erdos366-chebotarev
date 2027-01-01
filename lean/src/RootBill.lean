import BW78Context
import BO78Application

namespace Erdos366.RootBill
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 7500
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.QuotientTerm Erdos366.Projection
open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.BillGate
open Erdos366.RingGate Erdos366.AgreeGate Erdos366.DigitMotion
open Erdos366.SiteGate Erdos366.VectorGate
open Erdos366.FreshGate (ambient)
open NumberField Module
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {E V β Y : Type} [Field E] [NumberField E] [Fintype V] [Fintype β]
    {G D : ℕ} {A : Sites (𝓞 E) V (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)}
    [fi : ∀ i, Fintype ↥(L i)] [ne : ∀ i, Nonempty ↥(L i)]
    {tag : β → Sector} {t : Tree β Unit} {h s : ℝ}
    {v : Y → Vec (Fin (batch G) × Index E)}
    {k : ∀ i, Copy ((letters T tag (fun j => ↥(L j))).A i) Y}
    {Δ : Ctx T (fun i => (k i).V)}

/-- A single identity projection is the full tap used by matrixRead.
There is no alignment, asymptotic limit or lower estimate assumed here. -/
theorem root_quote
    (b : ImageRates A D M ambient t v (letters T tag (fun i => ↥(L i)))
      (fun _ => id) k Δ s) (n : V → ℕ) (hh : 0 ≤ h) (top : h ≤ s * marker G) :
    ∃ w : Asymptotic u,
      (∀ w', matrixRead T tag t A M L n h w' ↔ w' = w) ∧
      Tally D (finrank ℚ E) G t s
        (Erdos366.ReplaceGate.charge Δ (fun i y => reduction A n
          (table A.pos A.delta (frame E) (v ((k i).top y)))) h - w) := by
  let q := targets (fun _ : α => ∀ i, ↥(L i))
    [tapTest T (rootSector t) (fun _ => AddMonoidHom.id (Batch (localData A) n)) (le_refl h)]
  obtain ⟨w,hw,hd⟩ := (b (fun _ => reduction A n) h hh top).2 q
  refine ⟨w,hw,?_⟩
  change Tally _ _ _ _ _ (Erdos366.ReplaceGate.charge Δ (fun i y => reduction A n
    (table A.pos A.delta (frame E) (v ((k i).top y)))) h + 0 - w) at hd
  rwa [add_zero] at hd

/-- At scale one, any lower estimate from the earlier aligned comparison
transfers to the installed quotient tap at the cost of one allowance. -/
theorem transfer {S : Shape} {B e w c C : ℝ} {d : β → V → ℕ} {n : V → ℕ}
    (a : Labels A M L d) (old : Bounds T S (G:ℝ) (rootSector t) tag t n h B a)
    (hc : 0 < c) (vol : ∑ i, Real.log (Nat.card ↥(L i)) = (batch G:ℝ)*e*w)
    (len : ∀ i, c*batch G ≤ n i)
    (b : ImageRates A D M ambient t v (letters T tag (fun i => ↥(L i)))
      (fun _ => id) k Δ 1) (hh : 0 ≤ h) (top : h ≤ marker G)
    (ready : Ready D (finrank ℚ E) G C) :
    Asymptotic.const u ((batch G:ℝ) * (rootSector t).mass *
      (h*e*w*(1-rate S (offset G) (c*batch G)-penalty (levels S) (offset G) B))) -
      Erdos366.ShadowGate.budget u t G C (fun _ => 1) ≤
        Erdos366.ReplaceGate.charge Δ (fun i y => reduction A n
          (table A.pos A.delta (frame E) (v ((k i).top y)))) h := by
  obtain ⟨p,hp,err⟩ := root_quote b n hh (by rwa [one_mul])
  have step := old.2.2.2 e w c hc vol len
  have law := step.2 p (by
    convert (hp p).mpr rfl using 1)
  have margin := (abs_le.mp (err C ready).1).1
  apply le_trans (sub_le_sub law (le_refl (Erdos366.ShadowGate.budget u t G C (fun _ => 1))))
  rw [sub_eq_add_neg,add_comm]
  exact le_sub_iff_add_le.mp margin

end
end Erdos366.RootBill
#check Erdos366.RootBill.root_quote
#print axioms Erdos366.RootBill.root_quote
#check Erdos366.RootBill.transfer
#print axioms Erdos366.RootBill.transfer
