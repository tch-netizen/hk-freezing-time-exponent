import Challenge
import Switch
import PlanCap

/-! Induction on physical time. Each update either prolongs the current
interval or starts a new one at its terminal state. -/
namespace HK.Wire.Plan

variable {N k n : ℕ} {hN : N+1 = middle k}

def Running (hN : N+1 = middle k) (n : ℕ) : Prop :=
  ∃ r u t, u+t = n ∧ History hN r u t ∧ Cap hN (u+t)

theorem Running.step (hk : 2 ≤ k) (h : Running hN n)
    (ht : 2*(n+1) ≤ k^3) : Running hN (n+1) := by
  obtain ⟨r,u,t,rfl,hist,hcap⟩ := h
  have hk' : 0 < k := by omega
  have hg := hist.inputs (hcap.tentative hk' hist.rank.le hist.geometry hist.skips)
  by_cases hc : contact k r (u+t+1)
  · obtain ⟨f,g,hf,hn⟩ := has_pair hN hist.rank
    have hit := hist.hit hk hg hc hf hn
    have hnew := hist.restart hk hg hc hf hn hit ht
    have hcap' := hit.rows.cap hg.next.1 hit.span
      (fun i => (hit.cap i).trans (by linarith only))
    exact ⟨r+1,u+t+1,0,rfl,hnew,hcap'⟩
  · have hnew := hist.ordinary hg hc
    have hcap' := hcap.advance hk' hist.rank.le hist.geometry hist.skips
      (hg.same hist.current hc).1
    exact ⟨r,u,t+1,rfl,hnew,hcap'⟩

theorem running (hk : 2 ≤ k) (hN : N+1 = middle k) (n : ℕ) (ht : 2*n ≤ k^3) :
    Running hN n := by
  induction n with
  | zero =>
    have hk' : 0 < k := by omega
    exact ⟨0,0,0,rfl,history_start hk' hN,Or.inl (start_cap hk' hN)⟩
  | succ n ih => exact Running.step hk (ih (by omega)) ht

theorem chain_delay : Delay := by
  refine ⟨2,fun k hk _ n ht => ?_⟩
  have hN : middle k - 1 + 1 = middle k := by unfold middle; omega
  obtain ⟨r,u,t,rfl,h,_⟩ := running hk hN n ht
  exact h.moving

#print axioms Running.step
#print axioms running
#print axioms chain_delay

end HK.Wire.Plan
