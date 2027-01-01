import AZ78Curve


namespace Erdos366.GuardShift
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
variable {ι : Type} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}
variable {t : ℝ} [Fintype ι]
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {φ : ∀ i, Vec ι →+ G i}
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a b c : κ → ℝ} {h₀ h₁ hm : ℝ}
    {ha : ∀ j, a j ≤ h₀} {hb : ∀ j, b j ≤ h₁} {hc : ∀ j, c j ≤ hm}
    {p₀ p₁ pm : Asymptotic u}
variable {h : ℝ} {s : κ → ℝ} {hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1}
    {code : Codes g d readout}

/-- No external interpolation relation, growth bound or prescribed common
shift is needed. The projected tree has a convex price on the real line. -/
theorem quote_curve (T : Series u) (code : Codes g d readout)
    (hl : labels tag r) (ho : Ordered I r) {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop)
    (m : δ → ∀ i, G i →+ G i →+ G i) (φ : ∀ i, Vec ι →+ G i)
    (π : ∀ j i, G i →+ F j i) (q : List κ) (h : ℝ) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) :
    Curve (Quote T tag code I m φ r π q h s hs) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact warm_quote T code hl ho (le_refl |x|) φ m hd
      (menu T _ (rootSector r) π q (heights h s x |x|) (heights_le h hs x |x|))
  · intro x p hp
    obtain ⟨Q,_,_,Λ,j,b,v,f,w,e⟩ := hp
    rw [e]
    exact nonneg_list _ _ _
  · intro x y t p₀ p₁ pm ht u₀ u₁ um
    let z := (1-t)*x+t*y
    let M := max (max |x| |y|) |z|
    have a : |x| ≤ M := le_max_of_le_left (le_max_left ..)
    have b : |y| ≤ M := le_max_of_le_left (le_max_right ..)
    have c : |z| ≤ M := le_max_right .. 
    exact moving_bound code hl ho hd ht a b c rfl (by ring)
      (fun j _ => by unfold heights z; ring)
      ((quote_iff hl ho hd a).mp u₀) ((quote_iff hl ho hd b).mp u₁)
      ((quote_iff hl ho hd c).mp um)

end
end Erdos366.GuardShift
