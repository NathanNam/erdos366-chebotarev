import BJ78Code

namespace Erdos366.BinaryGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.TapPrice Erdos366.DigitMotion Erdos366.RawPacket
open Erdos366.QuotientTerm Erdos366.VectorGate
open Erdos366.GuardShift (Origin)
variable {F : Type} [Field F] [Fintype F] {n N : ℕ} {B C I J : Sector}
    {ι : Type} [Fintype ι] {A : Bool → Type} [∀ b, Fintype (A b)]
    {g : ∀ b, A b → (ι → ℤ)} {readout : Bool → (ι → ℤ) → Letter F n}
    {φ : ∀ _ : α, (ι → ℤ) →+ Letter F N}
    {z : Input T F J (2*n)} {s : Fin (2*n) → ℝ} {q : List (Fin (2*n))} {h : ℝ}

theorem binary_exact (code : Codes (k := fun _ : Unit => F) g (fun _ _ => n) readout)
    (pad : Padded u g readout φ) (hn : 2*n ≤ N)
    (ho : Ordered I (tree B C J)) (join : Joined I (atom T F B n) (atom T F C n) z)
    (all : ∀ j, j ∈ q) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1) (p : Asymptotic u) :
    request T B C I J code φ hn q h s hs 0 p ↔ p = charge z.ctx z.val h := by
  have a := code_alignment code pad hn ho.1 join
  have lab : labels (sectorOf B C) (tree B C J) := ⟨rfl,rfl⟩
  have f : ∀ t, request T B C I J code φ hn q h s hs 0 t → t = charge z.ctx z.val h :=
    fun _ he => align_price (hs := hs) code lab ho all a he
  refine ⟨f p,fun e => ?_⟩
  have ex : ∃ v, request T B C I J code φ hn q h s hs 0 v := by
    obtain ⟨Q,_,_,Λ,l,b,v,_,path,st,_⟩ := a
    exact ⟨_,Q,_,_,Λ,l,b,v,path,st,rfl⟩
  obtain ⟨v,hv⟩ := ex
  rwa [e,← f v hv]

theorem binary_origin (code : Codes (k := fun _ : Unit => F) g (fun _ _ => n) readout)
    (pad : Padded u g readout φ) (hn : 2*n ≤ N)
    (ho : Ordered I (tree B C J)) (join : Joined I (atom T F B n) (atom T F C n) z)
    (all : ∀ j, j ∈ q) (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 1)
    {R : ℝ} (lo : Asymptotic.const u R ≤ charge z.ctx z.val h) :
    Origin (request T B C I J code φ hn q h s hs) R :=
  field_origin (hs := hs) (tag := sectorOf B C) (r := tree B C J) code ⟨rfl,rfl⟩ ho all
    (witness (code_alignment code pad hn ho.1 join)) lo

end
end Erdos366.BinaryGate
