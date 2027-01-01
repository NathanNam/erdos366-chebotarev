import CT11Apply
namespace Erdos366.PacketCosts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open Erdos366.FixedTaps Erdos366.BillIdentity Erdos366.MarkerGate
open Erdos366.RegisterGate WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {X : Type}
    [Finite X] [Nonempty X] {A : Env X} {Λ : Type}
    {Z : Type} [AddCommGroup Z] {V : Λ → Type} [∀ w, AddCommGroup (V w)]

/-- Fixed background, with any identical readings encoded by two tables. -/
theorem fixed_table (S : WindowPrice.System E) (T : Test E A)
    (I : Λ → Sector) (y : X → Z) (g : ∀ w, Z →+ V w)
    (u u' : ∀ w, Table E A (I w) (g w ∘ y))
    (d : Λ → ℝ) (l : List Λ) (q : List (Mark E A)) (B N : ℝ) :
    netCost S.C T (tapList u d l + tests q) B N =
    netCost S.C T (tapList u' d l + tests q) B N := by
  apply S.C_transfer.eq (net_aff T _ B N) (net_aff T _ B N)
  intro L
  have a := fixed_bill L T u g d l (fun _ => y ∘ Prod.fst)
    (fun _ _ _ _ _ => Iff.rfl) q
  have b := fixed_bill L T u' g d l (fun _ => y ∘ Prod.fst)
    (fun _ _ _ _ _ => Iff.rfl) q
  have h := a.symm.trans b
  rw [lab_identity, lab_identity] at h
  unfold netCost
  rw [h]

open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.QuotientTerm Erdos366.TwoCuts Erdos366.PacketFamily Erdos366.RingGate
open Erdos366.LeafScale Erdos366.RawPacket
open Erdos366.ShadowGate (Ready)

/-- Compare different background tests offered for one common actual family. -/
theorem same_family {G D : ℕ} {β K Y : Type} [Fintype β] [Fintype K] [Fintype Y] [Nonempty Y]
    {δ : 𝓞 E} {t : Tree β Unit} {B : Env Y} {b : Family Y}
    {y : Y → K → Extension (batch G) δ} {T T' : Test E B}
    (off : Offers t B b y T) (off' : Offers t B b y T')
    (g : ∀ w, (K → Extension (batch G) δ) →+ V w)
    (d : Λ → ℝ) (l : List Λ) (q : List (Mark E B))
    (S : WindowPrice.System E) (a C : ℝ)
    (h : Ready D (Module.finrank ℚ E) G C)
    (hd : depth t ≤ D) (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector t))
    (hn : 0 < (Fintype.card K:ℝ) * batch G * (rootSector t).mass) :
    let u := (off.2 g d l).choose
    let u' := (off'.2 g d l).choose
    let N := (Fintype.card K:ℝ) * batch G * (rootSector t).mass
    netCost S.C T (tapList u d l + tests q) a N ≤
      netCost S.C T' (tapList u' d l + tests q) a N + (G:ℝ)^(-C)/2 := by
  intro u u' N
  have cap : overhead E K t G ≤ N * ((G:ℝ)^(-C)/4) :=
    total_bound K Module.finrank_pos h hd hj (coord_card E G)
  apply S.C_transfer.le (net_aff T _ a N) ((net_aff T' _ a N).add (.const _))
  intro L
  have bnd := paired_error ((off.2 g d l).choose_spec.2 L q)
    ((off'.2 g d l).choose_spec.2 L q) cap
  rw [sub_self, zero_add, lab_identity, lab_identity] at bnd
  unfold netCost
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hn]
  dsimp only [u,u',N] at *
  linarith only [bnd]

end
end Erdos366.PacketCosts
