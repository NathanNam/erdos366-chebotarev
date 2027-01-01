import SK1336End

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


open Finset Asymptotic ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs
set_option maxHeartbeats 1230000
set_option maxRecDepth 12000
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X D Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A₀ : ∀ k, Env (X k)}

variable (B : Fresh1247 C X Y) (Γ : ProbeCalculus.Internal.Ctx C D) (p : ∀ k, D k → X k)

def trade1337 (D E Y : Type) : ((D × Y) × E) ≃ (D × E) × Y where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {J : ι → Type} [∀ k, Finite (J k)] [∀ k, AddCommGroup (J k)]

omit [∀ k, Nonempty (X k)] in
theorem swap1337 (R : ProbeCalculus.Internal.Raw C J) (r : ∀ k, D k → J k) :
    (attach1247 B (Γ.att R r) (fun k z => p k z.1)).Iso
      ((attach1247 B Γ p).att R (fun k z => r k z.1))
      (fun _ => trade1337 ..) where
  env := .of_forall fun _ _ _ _ =>
    ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  body := by
    refine .of_forall fun k => ?_
    simp only [attach1247, ProbeCalculus.Internal.Ctx.more, ProbeCalculus.Internal.Ctx.prod,
      arrays1247, att_b, Body.comap_add, Body.comap_comap, Function.comp_def, add_assoc]
    have aux {G : Type 1} [AddCommMonoid G] (a b c d : G) :
        a + (b + (c + d)) = a + (d + (b + c)) := by ac_rfl
    exact aux (G:=Body (C.lab k) ((D k × Y k) × R.Y k)) _ _ _ _

theorem retain1337 (W R : Read C A₀) (hp : Γ.Assigns A₀ p) :
    let Λ := Γ.request (show ProbeCalculus.Internal.Read C A₀ from W).rep p
    amount1247 (attach1247 B Γ p) (fun k z => p k z.1) W -
      amount1247 Γ p (W ⊔ R) =
    (attach1247 B Λ (fun k z => p k z.1)).price - Λ.price -
      Λ.eval R (fun k z => p k z.1) := by
  intro Λ
  let W₀ : ProbeCalculus.Internal.Read C A₀ := W
  have he := (swap1337 B Γ p W₀.rep.P (fun k z => W₀.rep.f k (p k z))).price
  unfold amount1247
  have hs : Γ.eval (W ⊔ R) p = Γ.eval W p + Λ.eval R (fun k z => p k z.1) :=
    ProbeCalculus.Internal.Ctx.eval_sup hp W₀ R
  erw [hs]
  change (attach1247 B Γ p).price +
    (((attach1247 B Γ p).att W₀.rep.P (fun k z => W₀.rep.f k (p k z.1))).price -
      (attach1247 B Γ p).price - W₀.rep.P.seed.price) -
    (Γ.price + ((Λ.price - Γ.price - W₀.rep.P.seed.price) +
      Λ.eval R (fun k z => p k z.1))) = _
  have he' : ((attach1247 B Γ p).att W₀.rep.P (fun k z => W₀.rep.f k (p k z.1))).price =
      (attach1247 B Λ (fun k z => p k z.1)).price := he
  rw [he']
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.trade1337
#print axioms Erdos366.Skeleton.Neutral.swap1337
#print axioms Erdos366.Skeleton.Neutral.retain1337
