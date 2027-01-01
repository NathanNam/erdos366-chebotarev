import AX78Replay
import AU76Choice


namespace Erdos366.DigitMotion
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D} {e : ∀ i, Q i ≃ P i}
open Erdos366.Projection
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {I J : Sector} {h : ℝ}

abbrev targets (P : α → Type) (q : List (Test T G J h)) :
    Schedule T P G J h := q.map Sum.inr

omit [∀ i, Finite (G i)] in
theorem joint_iso (a : Γ.Iso Δ e) {M N : α → Type}
    (j : ∀ i, P i → M i) (l : ∀ i, Q i → N i)
    (v : ∀ i, P i → G i) (q : List (Test T G J h)) :
    joint (targets N q) Δ l (fun i => v i ∘ e i) =
      joint (targets M q) Γ j v := by
  have r : sequential ((targets M q).map (sendRequest T j v)) Δ (fun i => e i) =
      joint (targets M q) Γ j v :=
    iso_list _ a (fun _ => id)
  rw [reindex_joint] at r
  simpa only [joint,targets,List.map_map,Function.comp_def,sendRequest] using r

variable {β δ : Type} {t : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}
    {q : List (Test T G (rootSector t) h)} {r : Asymptotic u}

theorem replay_quote (a : Γ.Iso Δ e)
    (p : ProjectedQuote Γ I m z t (targets P q) r) :
    ProjectedQuote Δ I m (pull z (fun i => e i)) t (targets Q q) r := by
  obtain ⟨D,_,_,Ξ,j,b,v,rp,s,rfl⟩ := p
  obtain ⟨E,_,_,Λ,l,w,f,iso,k⟩ := replay_path a rp
  refine ⟨E,_,_,Λ,l,b,fun i => v i ∘ w i,f,?_,(joint_iso iso j l v q).symm⟩
  have eq : pull (pull z (fun i => e i)) l = pull (pull z j) (fun i => w i) := by
    funext n i x
    exact congrArg (z n i) (k i x)
  rw [eq]
  exact stable_pull s iso.ext

theorem quote_iso (a : Γ.Iso Δ e) :
    ProjectedQuote Δ I m (pull z (fun i => e i)) t (targets Q q) r ↔
      ProjectedQuote Γ I m z t (targets P q) r := by
  refine ⟨fun p => ?_,replay_quote a⟩
  have eq : pull (pull z (fun i => e i)) (fun i => (e i).symm) = z := by
    funext n i x
    simp only [Erdos366.TapPrice.pull,Function.comp_apply,Equiv.apply_symm_apply]
  exact eq ▸ replay_quote a.symm p

end
end Erdos366.DigitMotion
