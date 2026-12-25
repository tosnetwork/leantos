#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
check/toolchain.sh
sandbox=$(mktemp -d leantos_mutant_XXXXXXXX)
trap 'rm -rf -- "$sandbox"' EXIT
cp -R tvm "$sandbox/"
build() {
    bazel build --define checked=off --color=no "//$sandbox/tvm:tvm"
}
mutate() {
    local file="$sandbox/tvm/src/lib.rt"
    sed "$1" tvm/src/lib.rt >"$file"
    if cmp -s "$file" tvm/src/lib.rt || build >"$sandbox/log" 2>&1; then
        echo "Missing or accepted mutant: $1" >&2
        exit 1
    fi
    grep -E "^[[:space:]]*goal returns[-a-z0-9_]*-clause-($2)," "$sandbox/log" || {
        cat "$sandbox/log" >&2
        exit 1
    }
    echo "Rejected $1"
}
build
mutate 's/version < minver/version <= minver/' gate
mutate 's/bits < needed/bits <= needed/' gate
mutate 's/budget < spent/budget <= spent/' outcome
mutate 's/160/161/' arithmetic
mutate 's/j + 1 == x/j == x/' origin
mutate 's/i < n/i <= n/' underflow
mutate 's/^    if j == a { b }/    if j == a { a }/' source
mutate 's/budget < base as/budget <= base as/' gas_cost
mutate 's/x >= 1073741824/x > 1073741824/' range_fault
mutate 's/x + y > n/x + y >= n/' depth_fault
mutate 's/used += extra as u16/used += 0/' charged
mutate 's/i < n || empty/i < n/' extension
mutate 's/x <= 10 {/x < 10 {/' extension_byte
mutate 's/x != 247/x != 246/' signed_width
mutate 's/+ z as u16 + carry as u16/+ z as u16/' digit
mutate 's/!quiet { 4 }/quiet { 4 }/' overflow_code
mutate 's/else if y < x { 2 }/else if y < x { 1 }/' comparison_digit
mutate 's/k == 5 { c != 1 }/k == 5 { c == 1 }/' comparison_predicate
mutate 's/width <= limit/width < limit/' required_bits
mutate '/if invalid /s/!quiet/quiet/' invalid_size
mutate 's/n as u32 <= 257/n as u32 <= 256/' shifted_width
mutate 's/n < 260/n <= 260/' shifted_width
mutate '/if !quiet .* bad /s/!quiet/quiet/' shift_range
mutate 's/order != 0/order == 0/' extremum
mutate 's/order <= 1/order < 1/' extremum
mutate '/if proper /s/a < b/a <= b/' relation
mutate 's/links <= refs/links < refs/' capacity
mutate '/if op == 2 { refs/s/refs == 0/refs != 0/' empty
mutate '/if mode == 2 /s/size - a/0/' start_bound
mutate '/if mode == 4 /s/a + y as u32/y as u32/' end_bound
mutate 's/x as u32 + y as u32 <= n/(x as u32 + y as u32) < n/' span
mutate 's/bytes as u16 + 3/bytes as u16 + 2/' inline_bits
mutate 's/if hit { n } else { 0 }/if hit { 0 } else { n }/' consumed
mutate 's/index >= refs/index > refs/' reference_bound
mutate 's/if bit == want/if bit != want/' leading_count
mutate 's/field as u16 + 1/field as u16 + 0/' loaded_bits
mutate '/if preload { if fits/s/else if fits { 2 }/else if fits { 1 }/' slice_count
mutate 's/if signed { 257 } else { 256 }/if signed { 256 } else { 256 }/' dynamic_bits
mutate 's/(1 + field as u16)/(0 + field as u16)/' zero_fill
mutate '/byte as u16) + bit as u16/s/+ bit as u16/+ 0/' byte_order
mutate 's/if mask >= 4/if mask > 4/' level_width
mutate 's/if child >= depth/if child > depth/' slice_depth
mutate 's/if bit < level && present/if bit <= level \&\& present/' compact_index
mutate '/if loads /s/budget >=/budget >/' load_charge
mutate '/if bits == 0 .* { 0 } else { 9 }/s/refs == 0/refs != 0/' no_remainder
mutate 's/if success { 2 } else { 1 }/if success { 2 } else { 2 }/' quiet_stack
mutate '/n as u32 + x as u32 <= 1023/s/<= 1023/<= 1022/' builder_space
mutate '/n as u32 + x as u32 <= 1023/s/<= 4/<= 3/' builder_space
mutate '/if !fits .* { 8 }/s/!quiet/quiet/' capacity_error
mutate 's/^    limit - used$/    limit - 0/' available_units
mutate '/if finish { cost/s/+ 500/+ 499/' finalization
mutate 's/if kind < 2 { 0 } else { n }/if kind < 1 { 0 } else { n }/' stored_bits
mutate 's/if kind < 2 { 1 } else { r }/if kind < 2 { 0 } else { r }/' stored_refs
mutate 's/    kind == 1 && fits$/    kind == 1/' stored_cell
mutate 's/if rev == top/if rev != top/' operand_order
mutate 's/if !space { 8 } else if !fits/if !space { 5 } else if !fits/' write_priority
mutate 's/if quiet { 0 } else { failure }/if quiet { failure } else { 0 }/' write_exception
mutate 's/^    width - pos - 1$/    pos/' high_first
mutate 's/byte as u16 \* 8 + (7 - pos) as u16/byte as u16 * 8 + pos as u16/' low_first
mutate 's/words as u16 [*] 8 + 2/words as u16 * 8 + 1/' inline_bits_width
mutate 's/if set { pos } else { old }/if set { old } else { pos }/' payload_marker
mutate 's/t as u32 > limit as u32 + 2/t as u32 >= limit as u32 + 2/' repeat_value
mutate 's/if k == 66 { t == 3 }/if k == 66 { t == 2 }/' fill_value
mutate 's/!complete || given < needed/!complete || given <= needed/' inline_operands
mutate 's/tag < 2 { 2 } else if tag != 4/tag < 3 { 2 } else if tag != 4/' end_operand_order
mutate 's/16 + count as u32 [*] 272/8 + count as u32 * 272/' pruned_payload_width
mutate 's/8 + refs as u32 [*] 272/16 + refs as u32 * 272/' merkle_payload_width
mutate 's/lo as u32 <= 1024/lo as u32 <= 1023/' pruned_depth_limit
mutate 's/if special \&\& !valid/if special \&\& valid/' special_required
mutate 's/op == 139 { 12 }/op == 139 { 11 }/' push_header
mutate 's/1 + second \/ 64/2 + second \/ 64/' push_refs
mutate 's/3 + (second % 32)/4 + (second % 32)/' push_size
mutate 's/size < need || refs < count/size < need || refs <= count/' push_operands
mutate 's/^    op == 137 || op == 138$/    op == 137/' push_cold
mutate '/if k == 13 { 2 } else if k < 2/s/k == 13/k == 14/' flow_continuations
mutate '/if k >= 14 { 3 } else if k >= 4/s/k >= 4/k > 4/' flow_arguments
mutate '/k == 7 || k == 8 || (k >= 2/s/k == 8/k == 9/' flow_charge
mutate '/n as u16 + c as u16/s/) </) <=/' flow_priority
mutate '/if k == 13 { return if yes/s/{ 3 } else { 5 }/{ 5 } else { 3 }/' flow_branch
mutate '/if k == 11 { 2 } else if k == 0/s/k == 11/k == 10/' reference_arity
mutate '/if k == 0 || k == 9 || k == 10/s/k == 9/k == 8/' stack_arity
mutate '/if refs < need { return 6; }/s/refs < need/refs <= need/' reference_priority
mutate '/if k == 11 { return if yes/s/{ 2 } else { 3 }/{ 3 } else { 2 }/' target_choice
mutate 's/path >= 2 \&\& path <= 4/path >= 2 \&\& path < 4/' selected_load
mutate '/if k == 0 { (32,0) }/s/(32,0)/(16,0)/' residual_bits
mutate '/if k == 0 { (32,0) }/s/(16,1)/(16,0)/' residual_refs
mutate '/if x == 256 { depth }/s/256/255/' entire_stack
mutate '/if x == 258 { 7 }/s/x == 257/x == 256/' count_error
mutate '/if x > 10 .* x < 256/s/> 10/> 9/' count_price
mutate '/if right != 0 { right }/s/{ right }/{ arg_bad(p) }/' count_priority
mutate '/return if early .* p >= n/s/>= n/> n/' pass_priority
mutate '/if p != 256 .* p > 32/s/p - 32/p - 31/' split_price
mutate '/if depth > 32 .* wanted < available/s/depth - 32/depth - 31/' restore_price
mutate '/if !capture .* t > 0/s/(t-1,true)/(t,true)/' argument_suffix
mutate '/if !capture .* t > 0/s/(t-1,true)/(t-1,false)/' callee_marker
mutate '/if k >= 3 .* k < 9/s/k < 9/k < 8/' throw_price
mutate '/k >= 4 .* k % 2/s/k >= 4/k > 4/' throw_argument
mutate '/if f == 65539/s/return 2/return 7/' throw_fault_order
mutate '/if x >= 65536/s/65536/65535/' throw_fault_order
mutate '/mode < 2 || ((mode < 4)/s/mode < 4/mode < 3/' throw_condition
mutate '/else if b < start + 18/s/start + 23/start + 22/' throw_charges
mutate '/if g > b { 65536 }/s/65536/14/' throw_status
mutate '/let err = if n == 39/s/39/38/' loop_fault
mutate '/if n <= 32 .* n == 35/s/n == 35/n == 34/' loop_count_value
mutate '/if k >= 8 { 26 } else { 18 }/s/k >= 8/k > 8/' loop_price
mutate '/n == 0 .* (f == 0 || f == 2)/s/f == 2/f == 1/' loop_skip
mutate '/let quit = alt .* k < 8/s/k < 8/k < 7/' loop_alt
mutate '/(quit, !quit .* k % 2/s/== 0/== 1/' loop_tail
mutate '/if g <= b { g + a as u32 }/s/g <= b/g < b/' loop_charge
mutate '/i <= 5 || i == 7/s/i <= 5/i <= 6/' reg_valid
mutate '/else if i == 6 { 64 } else { 128 }/s/64/32/' reg_saved
mutate '/if short .* k != 12/s/k != 12/k != 13/' reg_priority
mutate '/if live { base + 1 }/s/base + 1/base + 2/' reg_marker
mutate '/if k == 4 || k == 7 { 1 } else if k == 8/s/k == 7/k == 6/' reg_dest
mutate '/if x > 10 { 34 } else { 18 }/s/x > 10/x >= 10/' reg_literal
mutate '/if occupied { return 9/s/return 9/return 8/' exit_slot
mutate '/k == 5 || (k == 3 .* !alt)/s/k == 5/k == 4/' exit_saved
mutate '/(k == 3) != alt/s/!=/==/' exit_hook
mutate '/alt || k == 7/s/7/6/' exit_then
mutate '/if changed .* k != 11/s/11/10/' exit_same
mutate '/!alt .* k != 14 .* jump/s/14/13/' exit_resume
mutate '/if k <= 12 { 26 }/s/<=/</' exit_price
mutate '/if m == 2 || (m == 3 .* k <= 2)/s/k <= 2/k < 2/' exit_fault
mutate '/if op <= 3 { 4 }/s/<=/</' var_prefix
mutate '/(width + 7) \/ 8/s/7/6/' var_bytes
mutate '/bytes \* 8 + var_prefix/s/8/7/' var_span
mutate '/if op < 4 { 120 }/s/120/119/' var_limit
mutate '/if needed > n { 9 }/s/>/>=/' var_read
mutate '/if used as u32 + field as u32 <= 1023/s/1023/1022/' var_write
mutate '/if !valid { return 5; }/s/return 5/return 8/' var_write
mutate '/x >= 240 { x as u16/s/+ 16/+ 15/' page_index
mutate '/x <= 239 { 0 }/s/- 239/- 238/' page_debug
mutate '/page_debug(x) <= available/s/<=/</' page_body
mutate '/page_index(x) == 16/s/16/17/' page_select
mutate '/if arg == 32768 { 0 }/s/32768/32767/' page_stack
mutate '/if tag == 3 { return 7; }/s/return 7/return 5/' page_stack
mutate '/else if at_end { 31 }/s/31/30/' page_cost
mutate '/(if b < spent { 14 } else { fault },spent)/s/</<=/' page_code
mutate '/if k == 256 .* k \/ 16/s/16/15/' catch_inputs
mutate '/if k == 256 .* k % 16/s/% 16/% 15/' catch_count
mutate '/if m == 7 { 1 } else if m > 7/s/{ 1 }/{ 0 }/' catch_setup
mutate '/if total < 2 + catch_inputs/s/</<=/' catch_entry
mutate '/depth - catch_inputs(k)/s/depth - catch_inputs(k)/depth/' catch_saved
mutate '/if m != 0 .* m != 3/s/m != 3/m != 4/' catch_reason
mutate '/if catch_count(k,0) as u32/s/>/>=/' catch_reason
mutate '/if catch_reason(k,m)/s/> 3/>= 3/' catch_exit
mutate '/if x <= 10 || (x >= 256/s/10/9/' closure_literal
mutate '/if x > cap { 5 }/s/>/>=/' closure_operand
mutate '/let top = closure_operand/s/256/255/' closure_pair
mutate '/if m == 2 && p > 1/s/> 1/> 2/' closure_bind
mutate '/if r == 0 { return n as u32/s/+ 1/+ 0/' closure_need
mutate '/if n > 32 { n - 32/s/n - 32/n - 31/' closure_spill
mutate '/if p == 0 && extra == n/s/== n/!= n/' closure_jump
mutate '/if p == n { 0 } else { closure_spill/s/+ 1/+ 0/' closure_return
mutate '/if op >= 2 { return if t == 4/s/>= 2/> 2/' size_type
mutate '/if t == 0 || x == 43/s/43/44/' size_entry
mutate '/if s == 8 { return 1; }/s/return 1/return 2/' size_branches
mutate '/let root = if t == 3/s/== 3/== 4/' size_cells
mutate '/size_branches(s) as u32 + w/s/+ w/+ 1 + w/' size_bits
mutate '/if s == 5 || s == 7/s/7/8/' size_links
mutate '/let chain = if d != 0/s/d - 1/d - 0/' size_refs
mutate '/if x == 40 || x as u16/s/40/41/' size_visits
mutate '/if p == 1 { return 44; }/s/44/43/' gas_prefix
mutate '/if p == 3 { return 4; }/s/return 4/return 5/' gas_operand
mutate '/let requested = x as u32 - 4/s/- 4/- 3/' gas_bound
mutate '/if op == 0 { maximum } else { initial }/s/== 0/== 2/' gas_budget
mutate '/if op == 3 || p == 2/s/p == 2/p == 1/' gas_early_commit
mutate '/if t == 2 || t == 0 { 0 } else { 26 }/s/26/27/' gas_suffix
mutate '/if t >= 2 { 76 } else { 5 }/s/76/75/' gas_finish
mutate '/if instruction <= budget/s/<=/</' gas_fault
mutate '/if k == 17 { return 9; }/s/return 9/return 8/' param_slot
mutate '/if k >= 18 && k < 273/s/273/272/' param_cost
mutate '/if s == 0 || s == 3 { return 5; }/s/== 3/== 4/' param_outer
mutate '/if code != 0 || k < 273/s/273/274/' param_error
mutate '/if k >= 273 { return (k - 273)/s/2000/2001/' param_value
mutate '/if param_error(k,s) != 0/s/+ 50/+ 49/' param_charge
mutate '/if param_charge(k,s,g) > g/s/> g/>= g/' param_status
mutate '/if k == 17 { 32 } else { 0 }/s/32/31/' param_width
mutate '/if s >= 5 { return 2; }/s/return 2/return 5/' global_fault
mutate '/if s == 1 { 0 } else { i as u16 + 1 }/s/== 1/== 2/' global_fee
mutate '/if k < 2 || s == 1 || i < n/s/i < n/i <= n/' global_size
mutate '/if j >= n as u16 { return 0; }/s/return 0/return 1/' global_read
mutate '/if s == 1 { 0 } else { 999 }/s/999/998/' global_value
mutate '/let shown = paid + 26/s/26/25/' global_suffix
mutate '/if s >= 2 { return 76; }/s/76/75/' global_cost
mutate '/if cost <= g as u32 { global_fault(s)/s/<=/</' global_status
mutate '/if h < 1024 { return 11/s/11 +/10 +/' address_span
mutate '/if h < 512 { return k >= 10/s/>= 10/>= 9/' address_kind
mutate '/if k < 2 || (k >= 8 && k < 12)/s/>= 8/>= 7/' address_shape
mutate '/if b > 1024 { return 2; }/s/> 1024/>= 1024/' address_entry
mutate '/b as u32 + a as u32 <= 1023/s/1023/1022/' address_space
mutate '/if k < 12 { 9 } else { 8 }/s/{ 9 }/{ 8 }/' address_fault
mutate '/if k < 12 { return if ok/s/{ 2 }/{ 1 }/' address_flag
mutate '/if h < 1152 { h - 896 }/s/896/895/' address_workchain
mutate '/if k != 0 { return if t == 3/s/t == 3/t == 2/' wire_entry
mutate '/n < 1023 && r as u16 + a as u16/s/<= 4/<= 3/' wire_valid
mutate '/if ok || k >= 6/s/>= 6/> 6/' wire_fault
mutate '/if !ok { return if k == 6/s/k == 6/k == 7/' wire_form
mutate '/pub fn wire_flag/,/^}/s/if k < 6/if k < 7/' wire_flag
mutate '/pub fn wire_bits/,/^}/s/n as u32 + 1/n as u32 + 2/' wire_bits
mutate '/pub fn wire_refs/,/^}/s/r as u16 + a as u16/r as u16 + 1/' wire_refs
mutate '/pub fn wire_cost/,/^}/s/112/111/' wire_cost
mutate '/pub fn div_entry/,/^}/s/f % 4 == 3/f % 4 == 2/' div_entry
mutate '/pub fn div_width/,/^}/s/k >= 7/k > 7/' div_width
mutate '/pub fn div_product/,/^}/s/k <= 5/k < 5/' div_product
mutate '/pub fn div_power/,/^}/s/k == 12/k == 11/' div_power
mutate '/pub fn div_select/,/^}/s/d == 0/d == 1/' div_select
mutate '/pub fn div_diff/,/^}/s/if borrow/if !borrow/' div_diff
mutate '/pub fn div_round/,/^}/s/cmp == 1/cmp == 0/' div_round
mutate '/pub fn div_status/,/^}/s/k < 8/k < 7/' div_status
mutate '/pub fn query_error/,/^}/s/k != 9/k == 9/' query_error
mutate '/pub fn query_load/,/^}/s/a != 4/a == 4/' query_load
mutate '/pub fn query_width/,/^}/s/k <= 4/k < 4/' query_width
mutate '/pub fn query_form/,/^}/s/if found { 3 }/if found { 2 }/' query_form
mutate '/pub fn query_gas/,/^}/s/fee + 7/fee + 6/' query_gas
mutate '/pub fn query_storage/,/^}/s/101/102/' query_storage
mutate '/pub fn query_forward/,/^}/s/65535/65534/' query_forward
mutate '/pub fn query_original/,/^}/s/49152/49153/' query_original
mutate '/pub fn read_mode/,/^}/s/k == 3/k == 2/' read_mode
mutate '/pub fn read_rank/,/^}/s/x-128/x-127/' read_rank
mutate '/pub fn read_allowed/,/^}/s/i % 2 == 1/i % 2 == 0/' read_allowed
mutate '/pub fn read_order/,/^}/s/i % 4 < 2/i % 4 < 3/' read_order
mutate '/pub fn read_choose/,/^}/s/!first/first/' read_choose
mutate '/pub fn read_mask/,/^}/s/3 } else/2 } else/' read_mask
mutate '/pub fn read_neighbor/,/^}/s/25 }/26 }/' read_neighbor
mutate '/pub fn read_route/,/^}/s/i >= 2/i > 2/' read_route
mutate '/pub fn update_hit/,/^}/s/x == 170/x == 171/' update_hit
mutate '/pub fn update_apply/,/^}/s/a < 4/a < 3/' update_apply
mutate '/pub fn update_mask/,/^}/s/2u8/1u8/' update_mask
mutate '/pub fn update_nodes/,/^}/s/3 } else/2 } else/' update_nodes
mutate '/pub fn update_old/,/^}/s/k < 6/k < 5/' update_old
mutate '/pub fn update_flag/,/^}/s/a < 4/a < 3/' update_flag
mutate '/pub fn update_builder/,/^}/s/k < 12/k < 11/' update_builder
mutate '/pub fn update_error/,/^}/s/5 } else/4 } else/' update_error
mutate '/pub fn trie_match/,/^}/s/bits < 3/bits < 4/' trie_match
mutate '/pub fn trie_edit/,/^}/s/x >= 2/x >= 1/' trie_edit
mutate '/pub fn trie_cells/,/^}/s/3 } else/2 } else/' trie_cells
mutate '/pub fn trie_base/,/^}/s/34 }/33 }/' trie_base
mutate '/pub fn trie_fault/,/^}/s/k == 7/k == 6/' trie_fault
mutate '/pub fn trie_route/,/^}/s/4 } else/3 } else/' trie_route
mutate '/pub fn trie_cut/,/^}/s/x < n/x <= n/' trie_cut
mutate '/pub fn trie_used/,/^}/s/3 } else/2 } else/' trie_used
mutate '/pub fn action_legal/,/^}/s/m < 1280/m < 1279/' action_legal
mutate '/pub fn action_append/,/^}/s/m < 1024/m <= 1024/' action_append
mutate '/pub fn action_mode/,/^}/s/k == 4 { 1/k == 4 { 0/' action_mode
mutate '/pub fn action_fee/,/^}/s/23 }/22 }/' action_fee
mutate '/pub fn action_fault/,/^}/s/return 8/return 5/' action_fault
mutate '/pub fn action_tag/,/^}/s/2907562126/2907562125/' action_tag
mutate '/pub fn action_bytes/,/^}/s/15 }/14 }/' action_bytes
mutate '/pub fn action_depth/,/^}/s/2 } else/1 } else/' action_depth
mutate '/pub fn child_base/,/^}/s/34 }/33 }/' child_base
mutate '/pub fn child_reject/,/^}/s/m >= 512/m > 512/' child_reject
mutate '/pub fn child_limit/,/^}/s/m \/ 8/m \/ 4/' child_limit
mutate '/pub fn child_spent/,/^}/s/limit < 18/limit <= 18/' child_spent
mutate '/pub fn child_charge/,/^}/s/limit + 1/limit + 0/' child_charge
mutate '/pub fn child_extra/,/^}/s/== 3/== 2/' child_extra
mutate '/pub fn child_status/,/^}/s/want > have/want >= have/' child_status
mutate '/pub fn child_slots/,/^}/s/\*4/*3/' child_slots
mutate '/pub fn digest_route/,/^}/s/k == 7/k == 8/' digest_route
mutate '/pub fn digest_error/,/^}/s/x >= 4/x > 4/' digest_error
mutate '/pub fn digest_setup/,/^}/s/k == 8/k == 7/' digest_setup
mutate '/pub fn digest_width/,/^}/s/s >= 8/s > 8/' digest_width
mutate '/pub fn digest_reverse/,/^}/s/s % 2/s % 3/' digest_reverse
mutate '/pub fn digest_append/,/^}/s/(s\/2)/(s\/4)/' digest_append
mutate '/pub fn digest_snake/,/^}/s/bytes\/33/bytes\/32/' digest_snake
mutate '/pub fn digest_base/,/^}/s/34 }/33 }/' digest_base
mutate '/pub fn public_op/,/^}/s/k-6/k-5/' public_op
mutate '/pub fn public_base/,/^}/s/k >= 13/k > 13/' public_base
mutate '/pub fn public_operand/,/^}/s/k != 2/k != 3/' public_operand
mutate '/pub fn public_gas/,/^}/s/3500/3501/' public_gas
mutate '/pub fn public_bad/,/^}/s/op <= 10/op < 10/' public_bad
mutate '/pub fn public_point/,/^}/s/return 7/return 6/' public_point
mutate '/pub fn public_key/,/^}/s/k-1/k-0/' public_key
mutate '/pub fn public_flag/,/^}/s/k < 13/k < 12/' public_flag
mutate '/pub fn bls_error/,/^}/s/7 }/6 }/' bls_error
mutate '/pub fn bls_early/,/^}/s/k != 20/k != 21/' bls_early
mutate '/pub fn bls_batch/,/^}/s/2835/2836/' bls_batch
mutate '/pub fn bls_verify/,/^}/s/83500/83501/' bls_verify
mutate '/pub fn bls_group/,/^}/s/6100/6101/' bls_group
mutate '/pub fn bls_flag/,/^}/s/k == 22/k == 21/' bls_flag
mutate '/pub fn bls_point/,/^}/s/j == 3/j == 4/' bls_point
mutate '/pub fn bls_map/,/^}/s/10 }/11 }/' bls_map
mutate '/pub fn ext_ml/,/^}/s/9100/9101/' ext_ml
mutate '/pub fn ext_falcon/,/^}/s/23063/23064/' ext_falcon
mutate '/pub fn ext_lms/,/^}/s/\*3/\*4/' ext_lms
mutate '/pub fn ext_poseidon/,/^}/s/3700/3701/' ext_poseidon
mutate '/pub fn ext_width/,/^}/s/8 }/7 }/' ext_width
mutate '/pub fn ext_output/,/^}/s/k < 4/k < 5/' ext_output
mutate '/pub fn ext_budget/,/^}/s/gas < 34/gas < 33/' ext_budget
mutate '/pub fn ext_terminal/,/^}/s/50 }/51 }/' ext_terminal
mutate '/pub fn checkpoint_save/,/^}/s/tag == 5/tag == 4/' checkpoint_save
mutate '/pub fn checkpoint_publish/,/^}/s/code <= 1/code <= 0/' checkpoint_publish
mutate '/pub fn checkpoint_resume/,/^}/s/kind < 2/kind < 3/' checkpoint_resume
mutate '/pub fn checkpoint_status/,/^}/s/resumed && fault/resumed || fault/' checkpoint_status
mutate '/pub fn nested_width/,/^}/s/level < 3/level < 2/' nested_width
mutate '/pub fn nested_dispatch/,/^}/s/1 } else { 2/2 } else { 1/' nested_dispatch
mutate '/pub fn nested_exit/,/^}/s/code != 0/code == 0/' nested_exit
mutate '/pub fn nested_finish/,/^}/s/50 }/49 }/' nested_finish
mutate '/pub fn credit_limit/,/^}/s/{ op-2 }/{ cap }/' credit_limit
mutate '/pub fn credit_pay/,/^}/s/used <= proposed/used < proposed/' credit_pay
mutate '/pub fn credit_left/,/^}/s/op == 1/op == 0/' credit_left
mutate '/pub fn credit_snapshot/,/^}/s/op == 1/op == 2/' credit_snapshot
mutate '/pub fn repeat_route/,/^}/s/mode == 2/mode == 3/' repeat_route
mutate '/pub fn repeat_delta/,/^}/s/mode == 3/mode == 2/' repeat_delta
mutate '/pub fn repeat_visits/,/^}/s/route < 2/route < 1/' repeat_visits
mutate '/pub fn repeat_status/,/^}/s/!outer/outer/' repeat_status
cp tvm/src/lib.rt "$sandbox/tvm/src/"
build
echo 'PASS: tvm mutants rejected, original restored'
