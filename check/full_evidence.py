"""Fail closed on missing proof, native replay, controls or empty evidence."""

import argparse
import hashlib
import json
import re
from pathlib import Path

import credit_native
import recovery_archive
import recovery_boot
import recovery_close
import recovery_history
import recovery_receipts
import vm_catalog
from compare import ROOT, SEND_TREES, tos_tree
from native_scope import cpp_receipt
from recovery_store import marker as storage_marker

from cells import payload, readers

GROUPS = {
    "proofs": [
        "RATOS 94 PASS",
        "RATOS 5714 PASS",
        "PASS mapping inventory 352 public decisions 83 driver functions and methods",
        "PASS seven fee terms, both rounding mutants rejected and restored",
        "PASS fifty-three decision maps, advance, reserve, link, cache and payload mutants rejected and restored",
        "PASS 291 VM decision maps, thirty-one shared mutants rejected and restored",
        "Refuted shared VM decode edit in AnTT and Lean",
        "Refuted shared VM operand edit in AnTT and Lean",
        "Refuted shared VM fits_width edit in AnTT and Lean",
        "Refuted shared VM slice_capacity edit in AnTT and Lean",
        "Refuted shared VM ref_fault edit in AnTT and Lean",
        "Refuted shared VM builder_fits edit in AnTT and Lean",
        "Refuted shared VM data_header edit in AnTT and Lean",
        "Refuted shared VM flow_price edit in AnTT and Lean",
        "Refuted shared VM throw_fault edit in AnTT and Lean",
        "Refuted shared VM register_valid edit in AnTT and Lean",
        "Refuted shared VM var_prefix edit in AnTT and Lean",
        "Refuted shared VM closure_spill edit in AnTT and Lean",
        "Refuted shared VM gas_fault edit in AnTT and Lean",
        "Refuted shared VM param_cost edit in AnTT and Lean",
        "Refuted shared VM address_entry edit in AnTT and Lean",
        "Refuted shared VM wire_valid edit in AnTT and Lean",
        "Refuted shared VM div_round edit in AnTT and Lean",
        "Refuted shared VM query_error edit in AnTT and Lean",
        "Refuted shared VM read_mode edit in AnTT and Lean",
        "Refuted shared VM update_nodes edit in AnTT and Lean",
        "Refuted shared VM trie_fault edit in AnTT and Lean",
        "Refuted shared VM action_legal edit in AnTT and Lean",
        "Refuted shared VM child_reject edit in AnTT and Lean",
        "Refuted shared VM digest_route edit in AnTT and Lean",
        "Refuted shared VM public_operand edit in AnTT and Lean",
        "Refuted shared VM bls_early edit in AnTT and Lean",
        "Refuted shared VM ext_output edit in AnTT and Lean",
        "Refuted shared VM checkpoint_save edit in AnTT and Lean",
        "Refuted shared VM nested_width edit in AnTT and Lean",
        "Refuted shared VM credit_left edit in AnTT and Lean",
        "Refuted shared VM repeat_delta edit in AnTT and Lean",
        "Lean/RATOS 982 fixed + 67 extra",
        "certificate 6536 PASS",
        "bounds 367 PASS",
        "PASS pool 47 paths, 127 rows",
        "PASS admission 52 paths, 172 rows",
        "PASS notifications 4 paths, 56 rows (28 accepted)",
        "Lean/RATOS 43 paths",
        "Lean/RATOS 10 paths",
        "Bridge.transport",
        "Finality.safety",
        "Finality.boundary",
        "Handover.progress",
        "Handover.changing",
        "Restart.across",
        "Elector.dust",
        "Elector.earliest",
        "Machine.dispatch",
        "Machine.gas",
        "Machine.within",
        "Machine.shuffleSuccess",
        "Machine.allWithin",
        "Machine.successOrigin",
        "Machine.Literal.inverse",
        "'Machine.Arithmetic.normal'",
        "'Machine.Arithmetic.quietValue'",
        "'Machine.Arithmetic.quietSuccess'",
        "'Machine.Arithmetic.reverse'",
        "'Machine.Arithmetic.cancel'",
        "'Machine.Arithmetic.underflow'",
        "'Machine.Arithmetic.headTail'",
        "'Machine.Arithmetic.digitBound'",
        "'Machine.Arithmetic.rowLegal'",
        "'Machine.Arithmetic.splitValue'",
        "'Machine.Arithmetic.rowValue'",
        "'Machine.Arithmetic.rowLength'",
        "'Machine.Arithmetic.productValue'",
        "'Machine.Arithmetic.productLength'",
        "'Machine.Arithmetic.productLegal'",
        "'Machine.Arithmetic.range'",
        "'Machine.Arithmetic.foldValue'",
        "'Machine.Arithmetic.fill'",
        "'Machine.Arithmetic.injectiveDigits'",
        "'Machine.Arithmetic.highBytes'",
        "'Machine.Arithmetic.fitsLoop'",
        "'Machine.Arithmetic.residue'",
        "'Machine.Arithmetic.blankValue'",
        "'Machine.Arithmetic.addLoop'",
        "'Machine.Arithmetic.multiplyLoop'",
        "'Machine.Arithmetic.complement'",
        "'Machine.Arithmetic.negateLoop'",
        "'Machine.Arithmetic.binaryLoop'",
        "'Machine.Arithmetic.binaryBound'",
        "'Machine.Arithmetic.extend'",
        "'Machine.Arithmetic.extendImmediate'",
        "'Machine.Arithmetic.digitsValue'",
        "'Machine.Arithmetic.digitsBound'",
        "'Machine.Arithmetic.decoded'",
        "'Machine.Arithmetic.observed'",
        "Machine.Comparison.opposite",
        "Machine.Comparison.immediate",
        "Machine.Comparison.check",
        "Machine.Bits.signedZero",
        "Machine.Bits.limit",
        "Machine.Shift.cancel",
        "Machine.Shift.rangeBeforeNull",
        "Machine.Shift.storedZero",
        "Machine.Shift.lastZero",
        "PASS signed integer operations rows 174466",
        "PASS slice comparisons 35932",
        "PASS slice capacity 3894",
        "Machine.Windows.suffixWindow",
        "Machine.Windows.splitConserves",
        "Machine.Windows.quietRestore",
        "PASS slice windows 11260",
        "Machine.Begins.exact",
        "Machine.Begins.samePrefix",
        "Machine.Begins.shortFirst",
        "Machine.Reads.firstChange",
        "Machine.Reads.reconstruct",
        "Machine.Reads.fixedIndex",
        "Machine.Reads.dynamicBit",
        "Machine.Loads.fixedIsDynamic",
        "Machine.Loads.truncated",
        "Machine.Loads.flagOnly",
        "Machine.Loads.partition",
        "Machine.Builder.room",
        "Machine.Builder.extend",
        "Machine.Builder.strict",
        "Machine.Builder.quiet",
        "Machine.Builder.spendCovered",
        "Machine.Builder.finalizeShort",
        "PASS slice builder rows 31337",
        "'Machine.Store.linked'",
        "'Machine.Store.inline'",
        "'Machine.Store.linkIndependent'",
        "'Machine.Store.linkSpace'",
        "'Machine.Store.inlineSpace'",
        "'Machine.Store.hardFailure'",
        "'Machine.Store.quietFailure'",
        "'Machine.Store.restoreOrder'",
        "'Machine.Store.allocationIff'",
        "'Machine.Store.overflowFree'",
        "'Machine.Store.underflow'",
        "'Machine.Store.badType'",
        "'Machine.Store.setupBound'",
        "'Machine.IntegerStore.dynamicWidth'",
        "'Machine.IntegerStore.fixedWidth'",
        "'Machine.IntegerStore.zeroFits'",
        "'Machine.IntegerStore.bigBounds'",
        "'Machine.IntegerStore.littleBounds'",
        "'Machine.IntegerStore.payloadLength'",
        "'Machine.IntegerStore.roundTrip'",
        "'Machine.IntegerStore.overflowFirst'",
        "'Machine.IntegerStore.invalidValue'",
        "'Machine.IntegerStore.quietRestore'",
        "'Machine.IntegerStore.accepted'",
        "'Machine.IntegerStore.truncated'",
        "'Machine.IntegerStore.invalidWidth'",
        "'Machine.IntegerStore.firstUnpaid'",
        "'Machine.IntegerStore.emptyStackGas'",
        "'Machine.BitStore.marked'",
        "'Machine.BitStore.blank'",
        "'Machine.BitStore.markerBound'",
        "'Machine.BitStore.widthBound'",
        "'Machine.BitStore.byteWidth'",
        "'Machine.BitStore.validValue'",
        "'Machine.BitStore.successIff'",
        "'Machine.BitStore.fullRefs'",
        "'Machine.BitStore.fillPayload'",
        "'Machine.BitStore.fillUnderflow'",
        "'Machine.BitStore.bitFirst'",
        "'Machine.BitStore.sizeFirst'",
        "'Machine.BitStore.missingRefs'",
        "'Machine.BitStore.truncated'",
        "'Machine.BitStore.refOnly'",
        "'Machine.BitStore.competingGas'",
        "'Machine.SpecialEnd.maskCount'",
        "'Machine.SpecialEnd.widthFits'",
        "'Machine.SpecialEnd.depthPair'",
        "'Machine.SpecialEnd.depthSequence'",
        "'Machine.SpecialEnd.prunedSuccess'",
        "'Machine.SpecialEnd.library'",
        "'Machine.SpecialEnd.proofFields'",
        "'Machine.SpecialEnd.updateFields'",
        "'Machine.SpecialEnd.depthMismatch'",
        "'Machine.SpecialEnd.ordinary'",
        "'Machine.SpecialEnd.underflow'",
        "'Machine.SpecialEnd.badFlag'",
        "'Machine.SpecialEnd.exoticSuccess'",
        "'Machine.SpecialEnd.allocationFirst'",
        "'Machine.SpecialEnd.exoticFailure'",
        "'Machine.SpecialEnd.completed'",
        "'Machine.DataPush.shortSlice'",
        "'Machine.DataPush.midSlice'",
        "'Machine.DataPush.longSlice'",
        "'Machine.DataPush.longCont'",
        "'Machine.DataPush.shortCont'",
        "'Machine.DataPush.bounds'",
        "'Machine.DataPush.bitWidth'",
        "'Machine.DataPush.windowBounds'",
        "'Machine.DataPush.savedLength'",
        "'Machine.DataPush.callLength'",
        "'Machine.DataPush.callAppend'",
        "'Machine.DataPush.callCharge'",
        "'Machine.DataPush.noRef'",
        "'Machine.DataPush.coldCharge'",
        "'Machine.DataPush.coldReady'",
        "'Machine.DataPush.referencedCall'",
        "PASS slice data push rows 10605",
        "'Machine.Flow.short'",
        "'Machine.Flow.wrongCont'",
        "'Machine.Flow.retBool'",
        "'Machine.Flow.invertRet'",
        "'Machine.Flow.invertAlt'",
        "'Machine.Flow.invertCall'",
        "'Machine.Flow.invertJump'",
        "'Machine.Flow.branchOrder'",
        "'Machine.Flow.selectOrder'",
        "'Machine.Flow.selectSame'",
        "'Machine.Flow.jumpSuffix'",
        "'Machine.Flow.jumpCost'",
        "'Machine.Flow.altKeepsStack'",
        "'Machine.Flow.retKeepsStack'",
        "'Machine.Flow.noBudget'",
        "'Machine.Flow.checkedType'",
        "'Machine.Flow.uncheckedType'",
        "PASS slice control flow rows 8026",
        "'Machine.RefFlow.missing'",
        "'Machine.RefFlow.missingSecond'",
        "'Machine.RefFlow.shortBeforeType'",
        "'Machine.RefFlow.wrongBeforeBranch'",
        "'Machine.RefFlow.inverseCall'",
        "'Machine.RefFlow.inverseJump'",
        "'Machine.RefFlow.inverseMixed'",
        "'Machine.RefFlow.childOrder'",
        "'Machine.RefFlow.bitInverse'",
        "'Machine.RefFlow.coldCall'",
        "'Machine.RefFlow.noRead'",
        "'Machine.RefFlow.bitSkip'",
        "'Machine.RefFlow.jumpData'",
        "'Machine.RefFlow.returnData'",
        "'Machine.RefFlow.firstLoad'",
        "'Machine.RefFlow.noMarkers'",
        "PASS slice reference flow rows 12394",
        "'Machine.ArgFlow.allArgs'",
        "'Machine.ArgFlow.boundedArgs'",
        "'Machine.ArgFlow.preservesDepth'",
        "'Machine.ArgFlow.savedAndSuffix'",
        "'Machine.ArgFlow.returnPriority'",
        "'Machine.ArgFlow.missingCount'",
        "'Machine.ArgFlow.immediateType'",
        "'Machine.ArgFlow.earlyDepth'",
        "'Machine.ArgFlow.rangeEnds'",
        "'Machine.ArgFlow.freeSplit'",
        "'Machine.ArgFlow.fullMove'",
        "'Machine.ArgFlow.copyCost'",
        "'Machine.ArgFlow.freeReturn'",
        "'Machine.ArgFlow.chargedReturn'",
        "'Machine.ArgFlow.calleeDropsPrefix'",
        "'Machine.ArgFlow.captureResumes'",
        "'Machine.ArgFlow.callResumes'",
        "'Machine.ArgFlow.lateShort'",
        "'Machine.ArgFlow.lateExhausted'",
        "'Machine.ArgFlow.returnSuffix'",
        "PASS slice argument flow rows 27091",
        "'Machine.ThrowFlow.shortOperand'",
        "'Machine.ThrowFlow.nullBeforeRange'",
        "'Machine.ThrowFlow.numberRange'",
        "'Machine.ThrowFlow.validCode'",
        "'Machine.ThrowFlow.skippedRange'",
        "'Machine.ThrowFlow.dynamicValue'",
        "'Machine.ThrowFlow.skipArgument'",
        "'Machine.ThrowFlow.inverted'",
        "'Machine.ThrowFlow.immediateCost'",
        "'Machine.ThrowFlow.explicitFourteen'",
        "'Machine.ThrowFlow.exhaustedFourteen'",
        "'Machine.ThrowFlow.zeroArgument'",
        "'Machine.ThrowFlow.maxDynamic'",
        "'Machine.ThrowFlow.implicitReturn'",
        "'Machine.LoopFlow.cycleSum'",
        "'Machine.LoopFlow.repeatBound'",
        "'Machine.LoopFlow.divergent'",
        "'Machine.LoopFlow.whileTest'",
        "'Machine.LoopFlow.untilCost'",
        "'Machine.LoopFlow.againCost'",
        "'Machine.LoopFlow.repeatCost'",
        "'Machine.LoopFlow.ordinaryCount'",
        "'Machine.LoopFlow.negativeSkip'",
        "'Machine.LoopFlow.endZero'",
        "'Machine.LoopFlow.whileZero'",
        "'Machine.LoopFlow.earlyExit'",
        "'Machine.LoopFlow.resume'",
        "'Machine.LoopFlow.rollback'",
        "'Machine.LoopFlow.exhausted'",
        "'Machine.LoopFlow.rangeCheck'",
        "'Machine.Register.savedBit'",
        "'Machine.Register.validIndex'",
        "'Machine.Register.missingVar'",
        "'Machine.Register.missingImm'",
        "'Machine.Register.badIndex'",
        "'Machine.Register.maskCost'",
        "'Machine.Register.longMask'",
        "'Machine.Register.tupleSize'",
        "'Machine.Register.reentryBound'",
        "'Machine.Register.popSave'",
        "'Machine.Register.selfAlt'",
        "'Machine.Register.oldCell'",
        "'Machine.Register.newCell'",
        "'Machine.Register.tupleGas'",
        "'Machine.Register.reentry'",
        "'Machine.Register.typeError'",
        "'Machine.ExitFlow.occupied'",
        "'Machine.ExitFlow.bothAlt'",
        "'Machine.ExitFlow.bothRet'",
        "'Machine.ExitFlow.andMiss'",
        "'Machine.ExitFlow.orHit'",
        "'Machine.ExitFlow.hookBypass'",
        "'Machine.ExitFlow.restored'",
        "'Machine.ExitFlow.changedNormal'",
        "'Machine.ExitFlow.changedAlternate'",
        "'Machine.ExitFlow.thenAlt'",
        "'Machine.ExitFlow.inverse'",
        "'Machine.ExitFlow.evaluate'",
        "'Machine.ExitFlow.saveAlt'",
        "'Machine.ExitFlow.liveAlt'",
        "'Machine.ExitFlow.selector'",
        "'Machine.ExitFlow.jump'",
        "'Machine.ExitFlow.call'",
        "'Machine.ExitFlow.prepared'",
        "'Machine.ExitFlow.shortCall'",
        "'Machine.ExitFlow.longExhausted'",
        "'Machine.VarInteger.shortest'",
        "'Machine.VarInteger.impossible'",
        "'Machine.VarInteger.minimalZero'",
        "'Machine.VarInteger.limit'",
        "'Machine.VarInteger.truncation'",
        "'Machine.VarInteger.shortHeader'",
        "'Machine.VarInteger.remainder'",
        "'Machine.VarInteger.rangeFirst'",
        "'Machine.VarInteger.noRoom'",
        "'Machine.VarInteger.exactSize'",
        "'Machine.VarInteger.prefixBits'",
        "'Machine.VarInteger.payloadBits'",
        "'Machine.VarInteger.nan'",
        "'Machine.VarInteger.noOperands'",
        "'Machine.VarInteger.loadBudget'",
        "'Machine.VarInteger.storeBudget'",
        "'Machine.Page.plain'",
        "'Machine.Page.length'",
        "'Machine.Page.truncated'",
        "'Machine.Page.complete'",
        "'Machine.Page.negative'",
        "'Machine.Page.direct'",
        "'Machine.Page.dynamic'",
        "'Machine.Page.empty'",
        "'Machine.Page.wrongType'",
        "'Machine.Page.outside'",
        "'Machine.Page.nan'",
        "'Machine.Page.firstCharge'",
        "'Machine.Page.noFault'",
        "'Machine.Page.returnCost'",
        "'Machine.Page.stringEnd'",
        "'Machine.Page.refused'",
        "'Machine.Page.exceptionCost'",
        "'Machine.Page.nanCost'",
        "'Machine.CatchFlow.missing'",
        "'Machine.CatchFlow.wrong'",
        "'Machine.CatchFlow.valid'",
        "'Machine.CatchFlow.keepAll'",
        "'Machine.CatchFlow.savedLength'",
        "'Machine.CatchFlow.savedBound'",
        "'Machine.CatchFlow.bodySize'",
        "'Machine.CatchFlow.returnCount'",
        "'Machine.CatchFlow.nested'",
        "'Machine.CatchFlow.caught'",
        "'Machine.CatchFlow.handlerUnderflow'",
        "'Machine.CatchFlow.normal'",
        "'Machine.CatchFlow.caughtStack'",
        "'Machine.CatchFlow.returnCaught'",
        "'Machine.CatchFlow.handlerRestored'",
        "'Machine.CatchFlow.callerRestored'",
        "'Machine.CatchFlow.unpaid'",
        "'Machine.CatchFlow.exhausted'",
        "'Machine.ClosureFlow.operandOK'",
        "'Machine.ClosureFlow.noOperand'",
        "'Machine.ClosureFlow.noContinuation'",
        "'Machine.ClosureFlow.topFirst'",
        "'Machine.ClosureFlow.rangeFirst'",
        "'Machine.ClosureFlow.copyBound'",
        "'Machine.ClosureFlow.invalidType'",
        "'Machine.ClosureFlow.overbound'",
        "'Machine.ClosureFlow.unrestricted'",
        "'Machine.ClosureFlow.fixed'",
        "'Machine.ClosureFlow.delayed'",
        "'Machine.ClosureFlow.alreadyBound'",
        "'Machine.ClosureFlow.boundSize'",
        "'Machine.ClosureFlow.noCopy'",
        "'Machine.ClosureFlow.onlyCopy'",
        "'Machine.ClosureFlow.noExtraCost'",
        "'Machine.ClosureFlow.returnOrder'",
        "'Machine.ClosureFlow.unpaid'",
        "'Machine.ClosureFlow.rotation'",
        "'Machine.ClosureFlow.delayedGas'",
        "'Machine.DataSize.ordinary'",
        "'Machine.DataSize.equalChildren'",
        "'Machine.DataSize.differentChildren'",
        "'Machine.DataSize.repeatedChildren'",
        "'Machine.DataSize.countRoot'",
        "'Machine.DataSize.sameBits'",
        "'Machine.DataSize.sameRefs'",
        "'Machine.DataSize.repeatCells'",
        "'Machine.DataSize.repeatRefs'",
        "'Machine.DataSize.nullTotals'",
        "'Machine.DataSize.noLimit'",
        "'Machine.DataSize.typeFirst'",
        "'Machine.DataSize.sliceNull'",
        "'Machine.DataSize.bounded'",
        "'Machine.DataSize.complete'",
        "'Machine.DataSize.quietFail'",
        "'Machine.DataSize.loudFail'",
        "'Machine.DataSize.unpaid'",
        "'Machine.DataSize.boundary'",
        "'Machine.DataSize.shortGas'",
        "'Machine.GasFlow.accept'",
        "'Machine.GasFlow.wide'",
        "'Machine.GasFlow.negative'",
        "'Machine.GasFlow.bounded'",
        "'Machine.GasFlow.exact'",
        "'Machine.GasFlow.unchanged'",
        "'Machine.GasFlow.nonfinite'",
        "'Machine.GasFlow.missing'",
        "'Machine.GasFlow.wrongType'",
        "'Machine.GasFlow.dropCost'",
        "'Machine.GasFlow.commitSurvives'",
        "'Machine.GasFlow.failedThrow'",
        "'Machine.GasFlow.failedHandler'",
        "'Machine.GasFlow.committedThrow'",
        "'Machine.GasFlow.returnCost'",
        "'Machine.GasFlow.unpaidCommit'",
        "'Machine.GasFlow.paidCommit'",
        "'Machine.GasFlow.restoredBudget'",
        "'Machine.GasFlow.tooSmall'",
        "'Machine.GasFlow.measurements'",
        "'Machine.ParamRead.empty'",
        "'Machine.ParamRead.nullParent'",
        "'Machine.ParamRead.numberParent'",
        "'Machine.ParamRead.shortTuple'",
        "'Machine.ParamRead.lastEntry'",
        "'Machine.ParamRead.shortParameters'",
        "'Machine.ParamRead.direct'",
        "'Machine.ParamRead.nested'",
        "'Machine.ParamRead.incomingShort'",
        "'Machine.ParamRead.incomingLast'",
        "'Machine.ParamRead.incomingNull'",
        "'Machine.ParamRead.longIndex'",
        "'Machine.ParamRead.longPrice'",
        "'Machine.ParamRead.shortPrice'",
        "'Machine.ParamRead.unpaid'",
        "'Machine.ParamRead.handler'",
        "'Machine.ParamRead.unpaidHandler'",
        "'Machine.ParamRead.unpaidReturn'",
        "'Machine.ParamRead.configDict'",
        "'Machine.ParamRead.nullValue'",
        "'Machine.GlobalReg.width'",
        "'Machine.GlobalReg.getSize'",
        "'Machine.GlobalReg.getUnchanged'",
        "'Machine.GlobalReg.getMissing'",
        "'Machine.GlobalReg.getPresent'",
        "'Machine.GlobalReg.replaceCharge'",
        "'Machine.GlobalReg.extend'",
        "'Machine.GlobalReg.nullOutside'",
        "'Machine.GlobalReg.untouched'",
        "'Machine.GlobalReg.padding'",
        "'Machine.GlobalReg.replacement'",
        "'Machine.GlobalReg.atIndex'",
        "'Machine.GlobalReg.bounded'",
        "'Machine.GlobalReg.underflow'",
        "'Machine.GlobalReg.badType'",
        "'Machine.GlobalReg.badIndex'",
        "'Machine.GlobalReg.unpaid'",
        "'Machine.GlobalReg.failedHandler'",
        "'Machine.GlobalReg.failedWrite'",
        "'Machine.GlobalReg.exactReturn'",
        "'Machine.Address.external'",
        "'Machine.Address.standard'",
        "'Machine.Address.signed'",
        "'Machine.Address.forbidden'",
        "'Machine.Address.loadTail'",
        "'Machine.Address.exact'",
        "'Machine.Address.standardStore'",
        "'Machine.Address.nullStore'",
        "'Machine.Address.missing'",
        "'Machine.Address.wrongBuilder'",
        "'Machine.Address.typeFirst'",
        "'Machine.Address.quiet'",
        "'Machine.Address.failedLoad'",
        "'Machine.Address.failedParse'",
        "'Machine.Address.flags'",
        "'Machine.Address.integer'",
        "'Machine.Address.absent'",
        "'Machine.Address.loud'",
        "'Machine.Address.restored'",
        "'Machine.Address.handlerGas'",
        "'Machine.DictWire.missing'",
        "'Machine.DictWire.builderMissing'",
        "'Machine.DictWire.badSlice'",
        "'Machine.DictWire.badBuilder'",
        "'Machine.DictWire.badRoot'",
        "'Machine.DictWire.emptyRoot'",
        "'Machine.DictWire.presentRoot'",
        "'Machine.DictWire.full'",
        "'Machine.DictWire.stored'",
        "'Machine.DictWire.decodeSuffix'",
        "'Machine.DictWire.loud'",
        "'Machine.DictWire.skip'",
        "'Machine.DictWire.wrapper'",
        "'Machine.DictWire.preWrapper'",
        "'Machine.DictWire.root'",
        "'Machine.DictWire.quiet'",
        "'Machine.DictWire.restored'",
        "'Machine.DictWire.preFailure'",
        "'Machine.DictWire.setupGas'",
        "'Machine.DictWire.handlerGas'",
        "'Machine.Division.positiveIdentity'",
        "'Machine.Division.identity'",
        "'Machine.Division.floor'",
        "'Machine.Division.nearest'",
        "'Machine.Division.half'",
        "'Machine.Division.ceiling'",
        "'Machine.Division.negative'",
        "'Machine.Division.lower'",
        "'Machine.Division.limits'",
        "'Machine.Division.selection'",
        "'Machine.Division.zero'",
        "'Machine.Division.addFirst'",
        "'Machine.Division.clippedPair'",
        "'Machine.Division.remOnly'",
        "'Machine.Division.invalid'",
        "'Machine.Division.absent'",
        "'Machine.Division.topType'",
        "'Machine.Division.badShift'",
        "'Machine.Division.quietShift'",
        "'Machine.Division.handler'",
        "'Machine.ConfigQuery.ceiling'",
        "'Machine.ConfigQuery.exact'",
        "'Machine.ConfigQuery.flat'",
        "'Machine.ConfigQuery.gasVariable'",
        "'Machine.ConfigQuery.storageZero'",
        "'Machine.ConfigQuery.forwardLump'",
        "'Machine.ConfigQuery.originalFloor'",
        "'Machine.ConfigQuery.globalSign'",
        "'Machine.ConfigQuery.history'",
        "'Machine.ConfigQuery.pair'",
        "'Machine.ConfigQuery.optional'",
        "'Machine.ConfigQuery.miss'",
        "'Machine.ConfigQuery.extra'",
        "'Machine.ConfigQuery.absent'",
        "'Machine.ConfigQuery.wrong'",
        "'Machine.ConfigQuery.oversized'",
        "'Machine.ConfigQuery.skipped'",
        "'Machine.ConfigQuery.cold'",
        "'Machine.ConfigQuery.shortReturn'",
        "'Machine.ConfigQuery.handler'",
        "'Machine.DictRead.member'",
        "'Machine.DictRead.found'",
        "'Machine.DictRead.empty'",
        "'Machine.DictRead.exact'",
        "'Machine.DictRead.strict'",
        "'Machine.DictRead.signedMin'",
        "'Machine.DictRead.signedMax'",
        "'Machine.DictRead.unsignedMin'",
        "'Machine.DictRead.unsignedMax'",
        "'Machine.DictRead.next'",
        "'Machine.DictRead.previous'",
        "'Machine.DictRead.noDelete'",
        "'Machine.DictRead.survivor'",
        "'Machine.DictRead.deleteLast'",
        "'Machine.DictRead.keySlice'",
        "'Machine.DictRead.rebuild'",
        "'Machine.DictRead.sameBranch'",
        "'Machine.DictRead.call'",
        "'Machine.DictRead.retained'",
        "'Machine.DictRead.unpaid'",
        "'Machine.DictWrite.set'",
        "'Machine.DictWrite.replace'",
        "'Machine.DictWrite.add'",
        "'Machine.DictWrite.untouched'",
        "'Machine.DictWrite.inserted'",
        "'Machine.DictWrite.erased'",
        "'Machine.DictWrite.unchanged'",
        "'Machine.DictWrite.lower'",
        "'Machine.DictWrite.upper'",
        "'Machine.DictWrite.noAllocation'",
        "'Machine.DictWrite.splitCost'",
        "'Machine.DictWrite.rewriteCost'",
        "'Machine.DictWrite.removalCost'",
        "'Machine.DictWrite.optional'",
        "'Machine.DictWrite.getBuilder'",
        "'Machine.DictWrite.addFlag'",
        "'Machine.DictWrite.builder'",
        "'Machine.DictWrite.underflow'",
        "'Machine.DictWrite.exhausted'",
        "'Machine.DictWrite.optionalRemove'",
        "'Machine.DictPrefix.first'",
        "'Machine.DictPrefix.second'",
        "'Machine.DictPrefix.insufficient'",
        "'Machine.DictPrefix.empty'",
        "'Machine.DictPrefix.consumed'",
        "'Machine.DictPrefix.conflict'",
        "'Machine.DictPrefix.absent'",
        "'Machine.DictPrefix.present'",
        "'Machine.DictPrefix.split'",
        "'Machine.DictPrefix.collapse'",
        "'Machine.DictPrefix.quiet'",
        "'Machine.DictPrefix.miss'",
        "'Machine.DictPrefix.jump'",
        "'Machine.DictPrefix.call'",
        "'Machine.DictPrefix.immediate'",
        "'Machine.DictPrefix.missingCode'",
        "'Machine.DictPrefix.exhausted'",
        "'Machine.DictPrefix.push'",
        "'Machine.DictPrefix.switch'",
        "'Machine.DictPrefix.trim'",
        "'Machine.Action.library'",
        "'Machine.Action.reference'",
        "'Machine.Action.byte'",
        "'Machine.Action.forbid'",
        "'Machine.Action.estimate'",
        "'Machine.Action.send'",
        "'Machine.Action.reserve'",
        "'Machine.Action.underflow'",
        "'Machine.Action.badMode'",
        "'Machine.Action.negative'",
        "'Machine.Action.overflow'",
        "'Machine.Action.maximum'",
        "'Machine.Action.length'",
        "'Machine.Action.rounded'",
        "'Machine.Action.estimateGas'",
        "'Machine.Action.sendGas'",
        "'Machine.Action.matchingTag'",
        "'Machine.Action.exhausted'",
        "'Machine.Action.sent'",
        "'Machine.Action.estimated'",
        "'Machine.Child.invalid'",
        "'Machine.Child.dynamicMissing'",
        "'Machine.Child.bound'",
        "'Machine.Child.clip'",
        "'Machine.Child.enough'",
        "'Machine.Child.over'",
        "'Machine.Child.paid'",
        "'Machine.Child.extra'",
        "'Machine.Child.ordinary'",
        "'Machine.Child.full'",
        "'Machine.Child.missing'",
        "'Machine.Child.requested'",
        "'Machine.Child.aborted'",
        "'Machine.Child.thrown'",
        "'Machine.Child.slotBound'",
        "'Machine.Child.noGas'",
        "'Machine.Child.isolated'",
        "'Machine.Child.exception'",
        "'Machine.Child.direct'",
        "'Machine.Child.dynamic'",
        "'Machine.Digests.zero'",
        "'Machine.Digests.unit'",
        "'Machine.Digests.negative'",
        "'Machine.Digests.seed'",
        "'Machine.Digests.unaligned'",
        "'Machine.Digests.cellKinds'",
        "'Machine.Digests.byteKinds'",
        "'Machine.Digests.sameWidth'",
        "'Machine.Digests.reversed'",
        "'Machine.Digests.builder'",
        "'Machine.Digests.noSetup'",
        "'Machine.Digests.chunks'",
        "'Machine.Digests.maximum'",
        "'Machine.Digests.alignmentFee'",
        "'Machine.Digests.exhausted'",
        "'Machine.Digests.commit'",
        "'Machine.Digests.extend'",
        "'Machine.Digests.scaleCost'",
        "'Machine.Digests.materialize'",
        "'Machine.Digests.finalize'",
        "'Machine.PublicOps.quiet'",
        "'Machine.PublicOps.samePrice'",
        "'Machine.PublicOps.missing'",
        "'Machine.PublicOps.wrong'",
        "'Machine.PublicOps.beforePrice'",
        "'Machine.PublicOps.checksig'",
        "'Machine.PublicOps.shortSignature'",
        "'Machine.PublicOps.shortKey'",
        "'Machine.PublicOps.reject'",
        "'Machine.PublicOps.suppress'",
        "'Machine.PublicOps.recovery'",
        "'Machine.PublicOps.tweak'",
        "'Machine.PublicOps.noPoint'",
        "'Machine.PublicOps.checkFee'",
        "'Machine.PublicOps.expensive'",
        "'Machine.PublicOps.invalidCost'",
        "'Machine.PublicOps.quietCost'",
        "'Machine.PublicOps.validation'",
        "'Machine.PublicOps.zeroScalar'",
        "'Machine.PublicOps.orderValue'",
        "'Machine.PairingOps.aggregate'",
        "'Machine.PairingOps.gOne'",
        "'Machine.PairingOps.gTwo'",
        "'Machine.PairingOps.higher'",
        "'Machine.PairingOps.verify'",
        "'Machine.PairingOps.priceSame'",
        "'Machine.PairingOps.simple'",
        "'Machine.PairingOps.mismatch'",
        "'Machine.PairingOps.stackFirst'",
        "'Machine.PairingOps.feeFirst'",
        "'Machine.PairingOps.unary'",
        "'Machine.PairingOps.clipped'",
        "'Machine.PairingOps.countFirst'",
        "'Machine.PairingOps.single'",
        "'Machine.PairingOps.double'",
        "'Machine.PairingOps.gOneOutput'",
        "'Machine.PairingOps.gTwoOutput'",
        "'Machine.PairingOps.compressed'",
        "'Machine.PairingOps.pairing'",
        "'Machine.PairingOps.orderValue'",
        "'Machine.VMExtensions.domain'",
        "'Machine.VMExtensions.partialGas'",
        "'Machine.VMExtensions.fetched'",
        "'Machine.VMExtensions.missing'",
        "'Machine.VMExtensions.unpaid'",
        "'Machine.VMExtensions.exact'",
        "'Machine.VMExtensions.tooShort'",
        "'Machine.VMExtensions.trueTag'",
        "'Machine.VMExtensions.falseTag'",
        "'Machine.VMExtensions.distinct'",
        "'Machine.VMExtensions.ml'",
        "'Machine.VMExtensions.acvp'",
        "'Machine.VMExtensions.padded'",
        "'Machine.VMExtensions.auth'",
        "'Machine.VMExtensions.suite'",
        "'Machine.VMExtensions.lms'",
        "'Machine.VMExtensions.leaf'",
        "'Machine.VMExtensions.permutation'",
        "'Machine.VMExtensions.hash'",
        "'Machine.VMExtensions.path'",
        "PASS slice extension API rows 126",
        "'Machine.Checkpoint.appendCost'",
        "'Machine.Checkpoint.compose'",
        "'Machine.Checkpoint.funded'",
        "'Machine.Checkpoint.exhausted'",
        "'Machine.Checkpoint.stable'",
        "'Machine.Checkpoint.latest'",
        "'Machine.Checkpoint.rollback'",
        "'Machine.Checkpoint.success'",
        "'Machine.Checkpoint.jumpNeverResumes'",
        "'Machine.Checkpoint.alternate'",
        "'Machine.Checkpoint.targetThrow'",
        "'Machine.Checkpoint.callerThrow'",
        "'Machine.Checkpoint.charges'",
        "'Machine.Checkpoint.bounded'",
        "'Machine.Checkpoint.secondShort'",
        "'Machine.Checkpoint.secondExact'",
        "'Machine.Checkpoint.tailShort'",
        "'Machine.Checkpoint.tailExact'",
        "'Machine.Checkpoint.uncommitted'",
        "'Machine.Checkpoint.mixed'",
        "PASS slice checkpoint rows 2576",
        "'Machine.Nested.compose'",
        "'Machine.Nested.exitCode'",
        "'Machine.Nested.bypass'",
        "'Machine.Nested.caught'",
        "'Machine.Nested.propagate'",
        "'Machine.Nested.reset'",
        "'Machine.Nested.skipTail'",
        "'Machine.Nested.rethrow'",
        "'Machine.Nested.transparent'",
        "'Machine.Nested.feeBound'",
        "'Machine.Nested.oneFrame'",
        "'Machine.Nested.totalBound'",
        "'Machine.Nested.funded'",
        "'Machine.Nested.stop'",
        "'Machine.Nested.full'",
        "'Machine.Nested.bounded'",
        "'Machine.Nested.sufficient'",
        "'Machine.Nested.distinguish'",
        "'Machine.Nested.recovered'",
        "'Machine.Nested.explicit'",
        "'Machine.Nested.short'",
        "'Machine.Nested.restored'",
        "PASS slice nested try rows 47364",
        "'Machine.Credit.accept'",
        "'Machine.Credit.requested'",
        "'Machine.Credit.capped'",
        "'Machine.Credit.paid'",
        "'Machine.Credit.setGuard'",
        "'Machine.Credit.acceptance'",
        "'Machine.Credit.commit'",
        "'Machine.Credit.rejected'",
        "'Machine.Credit.rebase'",
        "'Machine.Credit.append'",
        "'Machine.Credit.deniedSuffix'",
        "'Machine.Credit.counted'",
        "'Machine.Credit.preserved'",
        "'Machine.Credit.cleared'",
        "'Machine.Credit.creditRule'",
        "'Machine.Credit.zeroAfter'",
        "'Machine.Credit.notAccepted'",
        "'Machine.Credit.spent'",
        "'Machine.Credit.accepted'",
        "'Machine.Credit.tooLow'",
        "'Machine.Credit.exact'",
        "'Machine.Credit.acceptedException'",
        "'Machine.Credit.initialFields'",
        "'Machine.Credit.consumed'",
        "'Machine.Credit.charged'",
        "'Machine.Credit.conserved'",
        "'Machine.Credit.debitUsed'",
        "'Machine.Credit.updateFields'",
        "'Machine.Credit.meterStep'",
        "'Machine.Credit.meterTrace'",
        "'Machine.Credit.finalCharge'",
        "'Machine.Credit.controlledRange'",
        "'Machine.Credit.creditWithin'",
        "'Machine.Credit.terminalRange'",
        "PASS slice credit rows 13824",
        "'Machine.RepeatPair.repeatAppend'",
        "'Machine.RepeatPair.cycleBound'",
        "'Machine.RepeatPair.paidPrefix'",
        "'Machine.RepeatPair.unpaidPrefix'",
        "'Machine.RepeatPair.boundedOutcome'",
        "'Machine.RepeatPair.exactRun'",
        "'Machine.RepeatPair.affordable'",
        "'Machine.RepeatPair.normalCost'",
        "'Machine.RepeatPair.innerBreak'",
        "'Machine.RepeatPair.innerEscape'",
        "'Machine.RepeatPair.noBody'",
        "'Machine.RepeatPair.propagate'",
        "'Machine.RepeatPair.handled'",
        "'Machine.RepeatPair.outerBreak'",
        "'Machine.RepeatPair.alternate'",
        "'Machine.RepeatPair.thrown'",
        "'Machine.RepeatPair.zeroOuter'",
        "'Machine.RepeatPair.double'",
        "'Machine.RepeatPair.early'",
        "'Machine.RepeatPair.maximum'",
        "PASS slice repeat pair rows 14454",
        "PASS slice BLS API rows 770",
        "PASS slice public operations rows 5248",
        "PASS slice digest API rows 3298",
        "PASS slice child VM rows 1894",
        "PASS slice action rows 1451",
        "PASS slice dictionary prefix rows 14765",
        "PASS slice dictionary write rows 16188",
        "PASS slice dictionary read rows 14314",
        "PASS slice configuration rows 2736",
        "PASS slice division rows 27328",
        "PASS slice dictionary wrapper rows 6288",
        "PASS slice address rows 13056",
        "PASS slice address tail model rows 324",
        "PASS slice global register rows 4779",
        "PASS slice parameter read rows 14256",
        "PASS slice gas flow rows 19888",
        "PASS slice data size rows 32960",
        "PASS slice closure flow rows 79022",
        "PASS slice catch flow rows 55746",
        "PASS slice code page rows 107414",
        "PASS slice variable integer rows 14488",
        "PASS slice exit flow rows 76204",
        "PASS slice control register rows 48926",
        "PASS slice loop flow rows 50364",
        "PASS slice throw flow rows 24940",
        "PASS slice ENDXC rows 6896",
        "PASS slice ENDXC difference model rows 42",
        "PASS slice bit store rows 36455",
        "PASS slice fill priority model rows 8",
        "PASS slice integer store rows 36584",
        "PASS slice integer store priority model rows 4718",
        "PASS slice store rows 24456",
        "PASS slice STBREFQ model rows 482",
        "Machine.OpenCell.ends",
        "Machine.OpenCell.childOrder",
        "Machine.OpenCell.quietFailure",
        "Machine.OpenCell.coldShort",
        "Machine.OpenCell.strictGas",
        "PASS slice open rows 1238",
        "PASS slice XLOADQ model rows 18",
        "Machine.Metadata.width",
        "Machine.Metadata.rankMonotone",
        "Machine.Metadata.depthBound",
        "Machine.Metadata.hashIndex",
        "Machine.Metadata.depthIndex",
        "PASS slice metadata rows 1426",
        "PASS slice CLEVEL model rows 4",
        "Machine.Numbers.bigBound",
        "Machine.Numbers.signBoundary",
        "Machine.Numbers.padded",
        "Machine.Numbers.signedLimit",
        "PASS slice integer loads 23574",
        "PASS slice loads 19132",
        "PASS slice reads 4451",
        "PASS slice prefixes 9116",
        "Machine.Literal.fault",
        "PASS literal rows 72431",
        "Cells.byteRoundtrip",
        "Cells.Wide.byteRoundtrip",
        "Cells.Wide.semantic",
        "Cells.Frame.roundtrip",
        "Cells.Frame.byteRoundtrip",
        "Cells.Frame.exactFrame",
        "Cells.semantic",
        "Cells.Legacy.decodeFrame",
        "'Cells.MarkedCache.fields'",
        "'Cells.MarkedCache.entriesLength'",
        "'Cells.MarkedCache.indexLength'",
        "'Cells.MarkedCache.readBody'",
        "'Cells.MarkedCache.roundtrip'",
        "'Cells.MarkedCache.byteRange'",
        "'Cells.MarkedCache.byteRoundtrip'",
        "'Cells.MarkedCache.accepted'",
        "'Cells.MarkedLegacy.insertRoot'",
        "'Cells.MarkedLegacy.readBody'",
        "'Cells.MarkedLegacy.roundtrip'",
        "'Cells.MarkedLegacy.byteRange'",
        "'Cells.MarkedLegacy.byteRoundtrip'",
        "'Cells.MarkedLegacy.exactFrame'",
        "'Cells.MarkedLegacy.checkedRoundtrip'",
        "'Cells.MarkedLegacy.accepted'",
        "'Cells.Order.lookup'",
        "'Cells.Order.parentLookup'",
        "'Cells.Order.leafLookup'",
        "'Cells.Order.discovered'",
        "'Cells.Order.remaining'",
        "'Cells.Order.children'",
        "'Cells.Order.rootOrder'",
        "'Cells.Order.sameTarget'",
        "'Cells.Order.serialized'",
        "'Cells.Sharing.fields'",
        "'Cells.Sharing.keyEq'",
        "'Cells.Sharing.content'",
        "'Cells.Sharing.members'",
        "'Cells.Sharing.distinct'",
        "'Cells.Sharing.unique'",
        "'Cells.Sharing.reachable'",
        "'Cells.Sharing.lookup'",
        "'Cells.Sharing.sameSlot'",
        "'Cells.Sharing.branchMem'",
        "'Cells.Sharing.leafMem'",
        "'Cells.Sharing.branchOrder'",
        "'Cells.Sharing.childOrder'",
        "'Cells.Sharing.merged'",
        "'Cells.Sharing.serialized'",
        "'Cells.Chains.unaryWeight'",
        "'Cells.Chains.topBudget'",
        "'Cells.Chains.cutBound'",
        "'Cells.Chains.cutWeight'",
        "'Cells.Chains.lookup'",
        "'Cells.Chains.first'",
        "'Cells.Chains.ascendA'",
        "'Cells.Chains.ascendB'",
        "'Cells.Chains.apart'",
        "'Cells.Chains.left'",
        "'Cells.Chains.right'",
        "'Cells.Chains.serialized'",
        "'Cells.Chains.chainResult'",
        "'Cells.Chains.traced'",
        "'Cells.Chains.outputRoot'",
        "'Cells.Chains.inputRoot'",
        "'Cells.Chains.rootPreserved'",
        "'Cells.Chains.follow'",
        "'Cells.Chains.graphAccepted'",
        "'Cells.Chains.perSlot'",
        "'Cells.Chains.prefixSize'",
        "'Cells.Chains.exactSize'",
        "'Cells.Chains.fits'",
        "'Cells.Chains.fixed'",
        "'Cells.Chains.idempotent'",
        "'Cells.Chains.wireRoot'",
        "'Cells.Roots.mapSame'",
        "'Cells.Roots.mapOk'",
        "'Cells.Roots.equal'",
        "'Cells.Roots.success'",
        "'Cells.Roots.roots'",
        "'Cells.Order.layout'",
        "'Cells.Order.checked'",
        "'Cells.Order.validSlot'",
        "'Cells.Order.body'",
        "'Cells.Order.fitsOrder'",
        "'Cells.Order.orderRoots'",
        "'Cells.Order.wireRoots'",
        "'Cells.Sharing.liftMap'",
        "'Cells.Sharing.readLeafOk'",
        "'Cells.Sharing.readBranchOk'",
        "'Cells.Sharing.parentSlot'",
        "'Cells.Sharing.leafSlot'",
        "'Cells.Sharing.rootLayout'",
        "'Cells.Sharing.childLabels'",
        "'Cells.Sharing.layerSizes'",
        "'Cells.Sharing.slot'",
        "'Cells.Sharing.fitsGraph'",
        "'Cells.Sharing.input'",
        "'Cells.Sharing.roots'",
        "'Cells.Sharing.wireRoot'",
        "'Cells.Sharing.rootIndex'",
        "'Cells.Sharing.nonempty'",
        "'Cells.Sharing.graphShape'",
        "'Cells.Sharing.labelsBack'",
        "'Cells.Sharing.branchBack'",
        "'Cells.Sharing.loopOk'",
        "'Cells.Sharing.graphRead'",
        "'Cells.Sharing.idempotent'",
        "'Cells.Order.mappedParent'",
        "'Cells.Order.fixedParent'",
        "'Cells.Order.oneLayer'",
        "'Cells.Order.twoLayers'",
        "'Cells.Order.discoveryBack'",
        "'Cells.Order.layerBack'",
        "'Cells.Order.again'",
        "'Cells.Order.idempotent'",
        "'Cells.Depth.untouched'",
        "'Cells.Depth.grows'",
        "'Cells.Depth.rises'",
        "'Cells.Depth.minimal'",
        "'Cells.Depth.dualSchedule'",
        "'Cells.Depth.dualFits'",
        "'Cells.Depth.sameBound'",
        "'Cells.Depth.ordered'",
        "'Cells.Depth.raised'",
        "'Cells.Depth.scanIff'",
        "'Cells.Depth.checkIff'",
        "'Cells.Depth.reverseCheck'",
        "'Cells.Depth.bothDirections'",
        "'Cells.Depth.edgeBound'",
        "'Cells.Depth.listed'",
        "'Cells.Depth.numbered'",
        "'Cells.Depth.stable'",
        "'Cells.Depth.valueOk'",
        "'Cells.Depth.valueEq'",
        "'Cells.Depth.foldBound'",
        "'Cells.Depth.depthBound'",
        "'Cells.Depth.risingIff'",
        "'Cells.Depth.levelRises'",
        "'Cells.Depth.dominates'",
        "'Cells.Depth.scheduled'",
        "'Cells.Depth.exactDepth'",
        "'Cells.Depth.approved'",
        "'Cells.Depth.acceptedDepth'",
        "'Cells.Depth.sentinel'",
        "'Cells.Depth.update'",
        "'Cells.Reindex.plainIff'",
        "'Cells.Reindex.validIff'",
        "'Cells.Reindex.listed'",
        "'Cells.Reindex.activeIff'",
        "'Cells.Reindex.assigned'",
        "'Cells.Reindex.parent'",
        "'Cells.Reindex.reached'",
        "'Cells.Reindex.retained'",
        "'Cells.Reindex.liveIff'",
        "'Cells.Reindex.mapped'",
        "'Cells.Reindex.preimage'",
        "'Cells.Reindex.noDead'",
        "'Cells.Reindex.layout'",
        "'Cells.Reindex.atFuel'",
        "'Cells.Reindex.observation'",
        "'Cells.Reindex.ordered'",
        "'Cells.Reindex.respectsLimit'",
        "'Cells.Reindex.exactLimit'",
        "'Cells.Reindex.count'",
        "'Cells.Reindex.bounded'",
        "'Cells.Reindex.rowCost'",
        "'Cells.Reindex.walkCost'",
        "'Cells.Reindex.size'",
        "'Cells.Reindex.decoded'",
        "'Cells.Reindex.preserved'",
        "'Cells.Reindex.packed'",
        "'Cells.Reindex.noSplit'",
        "'Cells.Reindex.rootOrder'",
        "'Cells.Reindex.merged'",
        "'Cells.Reindex.compose'",
        "'Cells.Inverse.dropBytes'",
        "'Cells.Inverse.wordRead'",
        "'Cells.Inverse.listRead'",
        "'Cells.Inverse.recordRead'",
        "'Cells.Inverse.scanRead'",
        "'Cells.Inverse.unpackRead'",
        "'Cells.Inverse.plainIff'",
        "'Cells.Inverse.candidateFit'",
        "'Cells.Inverse.frameIff'",
        "'Cells.Inverse.cacheIff'",
        "'Cells.Inverse.plainFrame'",
        "'Cells.Inverse.sameReaders'",
        "'Cells.Inverse.byteReaders'",
        "'Cells.Inverse.witness'",
        "'Cells.Inverse.reindex'",
        "'Cells.Graph.slot'",
        "'Cells.Graph.heightEq'",
        "'Cells.Graph.push'",
        "'Cells.Graph.scanCons'",
        "'Cells.Graph.boundedCons'",
        "'Cells.Graph.suffix'",
        "'Cells.Graph.suffixIff'",
        "'Cells.Graph.scans'",
        "'Cells.Graph.structuralIff'",
        "'Cells.Graph.noDisagreement'",
        "'Cells.Graph.rootedIff'",
        "'Cells.Graph.rootedNonempty'",
        "'Cells.Graph.judgeIff'",
        "'Cells.Graph.sourceRoots'",
        "'Cells.Graph.targetRoots'",
        "'Cells.Graph.allGood'",
        "'Cells.Graph.mappedGood'",
        "'Cells.Graph.exact'",
        "'Cells.Graph.preserves'",
        "'Cells.Graph.allReachable'",
        "'Cells.Graph.afterDecode'",
        "'Cells.Graph.acceptsIff'",
        "'Cells.Graph.targetIff'",
        "'Cells.Graph.transferred'",
        "'Cells.Payload.halves'",
        "'Cells.Payload.mask'",
        "'Cells.Payload.marker'",
        "'Cells.Payload.cppEq'",
        "'Cells.Payload.last'",
        "'Cells.Payload.rustEq'",
        "'Cells.Payload.byteBound'",
        "'Cells.Payload.readers'",
        "'Cells.Payload.refused'",
        "'Cells.Payload.range'",
        "'Cells.Payload.partialByte'",
        "'Cells.Payload.field'",
        "'Cells.Payload.complete'",
        "'Cells.Payload.record'",
        "'Cells.Payload.refusedRecord'",
        "'Cells.Payload.reconstructed'",
        "'Cells.Payload.graph'",
        "'Cells.Payload.boundedDescriptor'",
        "'Cells.Payload.aligned'",
        "'Cells.Payload.tagged'",
        "'Cells.Frames.erase'",
        "'Cells.Frames.cover'",
        "'Cells.Frames.byIndex'",
        "'Cells.Frames.mapped'",
        "'Cells.Frames.nonincreasing'",
        "'Cells.Frames.manyLength'",
        "'Cells.Frames.bodyLength'",
        "'Cells.Frames.saved'",
        "'Cells.Frames.bodyLe'",
        "'Cells.Frames.bodyEq'",
        "'Cells.Frames.targetRow'",
        "'Cells.Frames.targetFit'",
        "'Cells.Frames.entryBound'",
        "'Cells.Frames.finalEntry'",
        "'Cells.Frames.cacheIff'",
        "'Cells.Frames.readIff'",
        "'Cells.Frames.transfers'",
        "'Cells.Frames.output'",
        "'Cells.Frames.reads'",
        "'Cells.Frames.checksumLength'",
        "'Cells.Frames.length'",
        "'Cells.Frames.frameBound'",
        "'Cells.Frames.equalLength'",
        "'Cells.Frames.translated'",
        "'Cells.Frames.certified'",
        "'Cells.Frames.noGrowth'",
        "'Cells.Frames.ordered'",
        "'Cells.Frames.reuse'",
        "'Cells.Frames.bodyMono'",
        "'Cells.Frames.lengthMono'",
        "'Cells.Frames.narrowed'",
        "'Cells.Width.capacity'",
        "'Cells.Width.fit'",
        "'Cells.Width.monotone'",
        "'Cells.Width.positive'",
        "'Cells.Width.threshold'",
        "'Cells.Width.scanEq'",
        "'Cells.Width.scanStart'",
        "'Cells.Width.agreement'",
        "'Cells.Width.repeated'",
        "'Cells.Width.counted'",
        "'Cells.Width.offsetFit'",
        "'Cells.Width.offsetMono'",
        "'Cells.Width.formula'",
        "'Cells.Width.sameIff'",
        "'Cells.Width.patched'",
        "'Cells.Width.minimum'",
        "'Cells.Width.usable'",
        "'Cells.Width.shortest'",
        "'Cells.Width.unique'",
        "'Cells.Width.canonical'",
        "'Cells.Width.preserved'",
        "'Cells.Visit.stay'",
        "'Cells.Visit.chain'",
        "'Cells.Visit.listed'",
        "'Cells.Visit.forward'",
        "'Cells.Visit.link'",
        "'Cells.Visit.batch'",
        "'Cells.Visit.each'",
        "'Cells.Visit.assign'",
        "'Cells.Visit.visit'",
        "'Cells.Visit.rootPass'",
        "'Cells.Visit.reachBound'",
        "'Cells.Visit.exactDomain'",
        "'Cells.Visit.lookup'",
        "'Cells.Visit.seenIff'",
        "'Cells.Visit.position'",
        "'Cells.Visit.mapped'",
        "'Cells.Visit.plain'",
        "'Cells.Visit.locate'",
        "'Cells.Visit.valid'",
        "'Cells.Visit.origin'",
        "'Cells.Visit.certificate'",
        "'Cells.Visit.accepts'",
        "'Cells.Visit.nonempty'",
        "'Cells.Visit.output'",
        "'Cells.Visit.ordered'",
        "PASS graph admission 512 completion pairs 96 width pairs 6 depth pairs 6 refusals",
        "PASS plain readers 24168 layout inputs 256 malformed inputs",
        "PASS reindex certificates 12035 projections 32 width pairs 17 refusals",
        "PASS weighted chains 1692 domain refusals 17",
        "PASS shared content 4011 domain refusals 16",
        "PASS shared graph order 6332 domain refusals 15",
        "PASS cells 24153 structural rows",
        "PASS cell observation controls 3408",
        "PASS recovery archive 1408 independent cursor profiles",
        "PASS recovery padded selectors 2 archive 2 queue",
        recovery_close.PROFILE,
        "PASS recovery unsigned fields 2 plus signs 8 refusals",
        "'Recovery.Close.bound'",
        "'Recovery.Close.atPhase'",
        "'Recovery.Close.corresponds'",
        "'Recovery.Close.projection'",
        "'Recovery.Close.preserved'",
        "'Recovery.Close.safe'",
        "'Recovery.Close.atomic'",
        "'Recovery.Close.refused'",
        "'Recovery.Close.fenced'",
        "'Recovery.Close.reopen'",
        "'Recovery.Close.uncertain'",
        "'Recovery.Close.checkpoint'",
        "'Recovery.Close.terminal'",
        "'Recovery.Close.staleRequest'",
        "'Recovery.Close.noRepeat'",
        "'Recovery.Close.retry'",
        "'Recovery.Joint.safeStep'",
        "'Recovery.Joint.safe'",
        "'Recovery.Joint.start'",
        "'Recovery.Joint.checkpoint'",
        "'Recovery.Joint.project'",
        "'Recovery.Joint.published'",
        "'Recovery.Joint.ordered'",
        "'Recovery.Joint.distinct'",
        "'Recovery.Joint.monotone'",
        "'Recovery.Joint.interrupted'",
        "'Recovery.Joint.complete'",
        "'Recovery.Joint.blockOnce'",
        "'Recovery.Joint.ackOnce'",
        "'Recovery.Joint.resumed'",
        "'Recovery.Joint.fees'",
        "'Recovery.Joint.noDoubleApply'",
        "'Recovery.Joint.witness'",
        "'Recovery.Archive.safe'",
        "'Recovery.Archive.progress'",
        "'Recovery.Archive.checkpoint'",
        "'Recovery.Archive.interrupted'",
        "'Recovery.Archive.blocked'",
        "'Recovery.Archive.independent'",
        "'Recovery.Archive.receiptIff'",
        "'Recovery.Archive.follow'",
        "'Recovery.Archive.resumed'",
        "'Recovery.Archive.pending'",
        "'Recovery.Archive.complete'",
        "'Recovery.Archive.checkpointEffects'",
        "'Recovery.Archive.noDoubleApply'",
        "'Recovery.Archive.fees'",
        "'Recovery.Archive.gap'",
        "PASS recovery transition rows 2330",
        "PASS recovery outbox edge trace 8",
        "PASS recovery publication profiles 128",
        "'Recovery.claim'",
        "'Recovery.fifo'",
        "'Recovery.ackStep'",
        "'Recovery.preserved'",
        "'DecisionMap.cellPayload'",
        "'DecisionMap.cellPayloadGuard'",
        "'DecisionMap.cellPayloadHeader'",
        "'DecisionMap.cellPayloadWire'",
        "'DecisionMap.cellPayloadMove'",
        "'DecisionMap.cellPayloadGraph'",
        "PASS whole frames 1152 reindexings 25 refusals 4 cache boundaries",
        "Refuted shared payload edit in AnTT and Lean",
        "PASS Rattle payload decisions 65536 inputs and 768 ordinary frames",
        "'DecisionMap.cellDepthStep'",
        "'DecisionMap.ack'",
        "'DecisionMap.durablePrefix'",
        "'DecisionMap.repair'",
        "'Recovery.gap'",
        "'Recovery.finalized'",
        "'Recovery.hold'",
        "'Recovery.progress'",
        "'Recovery.settle'",
        "'Recovery.cut'",
        "'Recovery.publication'",
        "'Recovery.replayOnce'",
        "'DecisionMap.sourceStage'",
        "'DecisionMap.sourceRelease'",
        "'Recovery.retainedSource'",
        "'Recovery.releasedSource'",
        "'Recovery.failedSourceAck'",
        "'Recovery.sameSource'",
        "'Recovery.deliverBound'",
        "'Recovery.terminalDelivery'",
        "'Recovery.deliveries'",
        "'Recovery.singleCrossing'",
        "'Recovery.sourceOrder'",
        "'Recovery.retryAfterCut'",
        "PASS CP0 756 ranges 9072 dispatches 96 arithmetic 8928 shuffle 19086 compound 2694 dynamic 3884 tuple rows",
        "Elector.conservation",
        "PASS elector 110 model rows",
        "PASS restart 18 actions",
        "Handover.transition",
        "PASS handover 8 native gates 18 model windows",
        "PASS shared threshold: C++ wide, C++ portable, Rust",
    ],
    "native": [
        "cpp128 94 PASS",
        "portable 94 PASS",
        "Rust 94 PASS",
        "cpp 5615 PASS",
        "rust 5615 PASS",
        "PASS: native fee table",
        "PASS pool fresh 28 transactions per engine",
        "PASS pool admission 68 transactions per engine, 24 ID and 28 input cases",
        "PASS payments 18 paths, 102 rows (102 accepted)",
        "PASS payment process restart 12 snapshots",
        "transfer replay: 43 cases, 73 transactions and 6 refusals; agree: rules, cpp, rust",
        "four-way 4902 invalid 1048 below 586 sufficient",
        "PASS finality 13 traces 241 events",
        "PASS blocks 366 accepted 26 rejected 576 transactions 112 outputs 79 dependencies 3 rollback controls",
        "PASS restart native C++ 2 reopens 13 actor cases Rust 21 cuts",
        "PASS elector native 110 dual VM calls",
        "PASS elector rollback 86",
        "PASS CP0 stack encodings 7544",
        "PASS VM 17856 native shuffle calls per client",
        "PASS VM 7768 native tuple calls per client",
        "PASS VM 5388 native dynamic calls per client",
        "PASS VM 38166 native compound calls per client, 3 model-only rows",
        "PASS VM 192 native arithmetic calls per client",
        "PASS signed integer operations native calls per client 348932",
        "PASS slice comparison calls per client 71864",
        "PASS slice capacity calls per client 7788",
        (
            "PASS slice window calls per client 22520 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice data push calls per client 21210 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice control flow calls per client 16052 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice reference flow calls per client 24788 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice argument flow calls per client 54182 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice control register calls per client 97852 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice exit flow calls per client 152408 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice variable integer calls per client 28976 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice code page calls per client 214828 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice catch flow calls per client 111492 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice closure flow calls per client 158044 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice data size calls per client 65920 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice gas flow calls per client 39776 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice address calls per client 26112 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice dictionary wrapper calls per client 12576 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice division calls per client 54656 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice configuration calls per client 5472 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice dictionary read calls per client 28628 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice dictionary write calls per client 32376 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice dictionary prefix calls per client 29530 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice action calls per client 2902 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice child VM calls per client 3788 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice digest API calls per client 6596 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice public operations calls per client 10496 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice BLS API calls per client 1540 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice extension API calls per client 252 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice checkpoint calls per client 5152 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice nested try calls per client 94728 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice credit calls per client 27648 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice repeat pair calls per client 28908 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN FA52-55 address tail discrepancies 648 v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice parameter read calls per client 28512 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice global register calls per client 9558 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice loop flow calls per client 100728 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice throw flow calls per client 49880 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice ENDXC calls per client 13792 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN ENDXC discrepancies 72 gas 12 depth v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice bit store calls per client 72910 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN STZEROES STONES discrepancies 16 operand priority v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice integer store calls per client 73168 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN integer store discrepancies 9436 precedence and NaN v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice store calls per client 48912 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN STBREFQ STBREFRQ discrepancies 964 source builders v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice builder calls per client 62674 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice open calls per client 2476 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN XLOADQ discrepancies 36 quiet failures v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice metadata calls per client 2852 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "OPEN CLEVEL discrepancies 8 masks 2 4 5 6 v16 v17 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice integer load calls per client 47148 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice load calls per client 38264 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice read calls per client 8902 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        (
            "PASS slice prefix calls per client 18232 "
            "ebf3863464e4dc1a63bab9ef06ea2c3bae2c5df9 "
            "2a8bc571a73739d7c1d5fb78eaa70f5faf1d2cb161847721b645464a828f6991"
        ),
        "PASS literal native calls per client 144862",
        "PASS corpus conformance-ref-cli 171253",
        "PASS corpus conformance 171253",
        "PASS corpus conformance-ref-cli 10290",
        "PASS corpus conformance 10290",
        "PASS cache reserialization 128 per engine",
        "PASS cells native 24153 cases and 5040 fixtures per engine",
        *readers.MARKERS,
        *payload.MARKERS,
        "PASS visit 768 tables 10 layouts 4 edits rejected and restored",
        "PASS width counters 1188 checks 432 root differences 4 edits rejected and restored",
        *credit_native.MARKERS,
        "PASS reindexed frames 2304 native calls per engine",
        *recovery_boot.tool_marks(),
        *recovery_boot.MARKERS,
        *recovery_history.MARKERS,
        *recovery_archive.MARKERS,
        *recovery_close.MARKERS,
        storage_marker("TRANSFER_CLI"),
        storage_marker("BLOCK_RUST"),
        "PASS recovery 366 blocks 47 segments 576 transactions 112 messages 6 cuts per engine",
    ],
    "controls": [
        "PASS: original accepted, t/3 rejected on postcondition, original restored",
        "PASS: seven certificate mutants rejected, original restored",
        "PASS: eight pool mutants rejected, original restored",
        "PASS: finality mutant rejected, original restored",
        "PASS: handover mutants rejected, original restored",
        "PASS: restart mutant rejected, original restored",
        "PASS: elector mutants rejected, original restored",
        "PASS: tvm mutants rejected, original restored",
        "PASS: cells mutants rejected, original restored",
        "PASS: recovery mutants rejected, original restored",
        "PASS: three block mutants rejected, original restored",
        "PASS finality comparator controls",
        "PASS: vote, parent and release mutants rejected, original restored",
        "PASS: fee rounding, split, lump, flat limit, debt and overflow mutants rejected, original restored",
        "PASS: seven transfer mutants rejected, original restored",
        "EXPECTED REJECTION Lean rfl",
        "EXPECTED REJECTION AnTT TypeMismatch",
        "EXPECTED REJECTION (t * 2 + 2)",
        "EXPECTED REJECTION ((total_weight % 3) * 2 + 2)",
        "EXPECTED REJECTION (2 * total as u128 + 2)",
    ],
}
COUNTS = {
    "pool.jsonl": 56,
    "admission.jsonl": 136,
    "payments.jsonl": 168,
    "block/TRANSFER_CLI.jsonl": 392,
    "block/BLOCK_RUST.jsonl": 392,
    "transfer/cpp.jsonl": 158,
    "transfer/rust.jsonl": 158,
    "transfer/ratos.jsonl": 106,
}
TARGETS = [
    "quorum",
    "validator",
    "fees",
    "transfer",
    "pool",
    "certificates",
    "finality",
    "blocks",
    "handover",
    "restart",
    "elector",
    "tvm",
    "cells",
    "recovery",
]


def validate(group, text):
    statuses = [line.strip() for line in text.splitlines() if "Exit status:" in line]
    if "SKIPPED" in text or "sorryAx" in text or statuses != ["Exit status: 0"]:
        raise ValueError("missing or skipped suite")
    for marker in GROUPS[group]:
        if marker not in text:
            raise ValueError(marker)
    if group == "controls" and len(re.findall("^Rejected ", text, re.MULTILINE)) != 391:
        raise ValueError("mutation count")
    if group == "proofs":
        for name in TARGETS:
            if not re.search(
                rf"^[0-9a-f]{{64}}  bazel-bin/{name}/{name}\.theorem$",
                text,
                re.MULTILINE,
            ):
                raise ValueError(name)


def count_rows(path, n):
    lines = path.read_text().splitlines()
    if len(lines) != n:
        raise ValueError(f"{path}: wanted {n}, saw {len(lines)}")
    for line in lines:
        if not json.loads(line):
            raise ValueError(f"{path}: empty record")


def check_controls(controls):
    expected = {
        "changed": "1",
        "missing": "1",
        "duplicate": "1",
        "extra": "1",
        "restored": "0",
    }
    rows = [line.split(maxsplit=2) for line in controls.splitlines()]
    if len(rows) != len(expected) or any(len(row) < 2 for row in rows):
        raise ValueError("control records")
    if {row[0]: row[1] for row in rows} != {
        key: "exit=" + val for key, val in expected.items()
    }:
        raise ValueError("control exits")


def check_main(log, revisions):
    if len(revisions) != 4 or any(
        not re.fullmatch("[0-9a-f]{40}", rev) for rev in revisions
    ):
        raise ValueError("missing source revisions")
    tos, rtos = revisions[-2:]
    if rtos != "44ef248666a7de7a61e2ea2ca6c1f11cdd6ebcfc":
        for marker in (
            "Pool baseline followed by reviewed main replay " + tos + " " + rtos,
            "Main transfer executor selected " + rtos,
            "PASS reviewed executor pool and block replays " + tos + " " + rtos,
        ):
            if marker not in log.splitlines():
                raise ValueError(marker)


def check_cpp(log, tos):
    integrated = tos_tree(ROOT.parent / "tos", tos) in SEND_TREES
    receipts = [line for line in log.splitlines() if line.startswith("PASS main C++ ")]
    expected = (
        [cpp_receipt(stage, tos) for stage in ("transfer", "pool-block", "recovery")]
        if integrated
        else []
    )
    if sorted(receipts) != sorted(expected):
        raise ValueError("missing, unexpected or mismatched C++ receipt")
    return integrated


def compare_transfers(frozen, current):
    def record(line):
        row = json.loads(line)
        if "answer" in row:
            answer = json.loads(row["answer"])
            if "elapsed_time" in answer:
                time = answer["elapsed_time"]
                if type(time) not in (int, float) or not 0 <= time < float("inf"):
                    raise ValueError("invalid emulator timing")
                answer["elapsed_time"] = 0
            row["answer"] = answer
        return json.dumps(row, sort_keys=True, allow_nan=False)

    pairs = zip(
        frozen.read_text().splitlines(), current.read_text().splitlines(), strict=True
    )
    for index, (before, after) in enumerate(pairs, 1):
        if record(before) != record(after):
            raise ValueError(f"changed C++ transfer evidence at row {index}")


def audit(d):
    log = (d / "suite.log").read_text()
    vm_catalog.catalog(GROUPS["native"], log)
    for group in GROUPS:
        validate(group, log)
    controls = (d / "controls.log").read_text()
    check_controls(controls)
    revisions = (d / "revision").read_text().splitlines()
    check_main(log, revisions)
    recovery_receipts.validate(log, recovery_receipts.manifest(*revisions[-2:]))
    if check_cpp(log, revisions[-2]):
        compare_transfers(d / "transfer/cpp.jsonl", d / "transfer-main/cpp.jsonl")
    counts = dict(COUNTS)
    if "Pool code unchanged at reviewed main pair" in log:
        if "Reviewed proof-only change" not in log:
            raise ValueError("missing main transfer run")
        counts.update(
            {
                name.replace("transfer/", "transfer-main/"): n
                for name, n in COUNTS.items()
                if name.startswith("transfer/")
            }
        )
    if "Pool baseline followed by reviewed main replay" in log:
        if (
            "Main transfer executor selected" not in log
            or "PASS reviewed executor pool and block replays" not in log
        ):
            raise ValueError("missing reviewed execution")
        counts.update(
            {
                name.replace("transfer/", "transfer-main/")
                if name.startswith("transfer/")
                else "main-" + name: n
                for name, n in COUNTS.items()
            }
        )
    for name, n in counts.items():
        count_rows(d / name, n)
    for name in ("suite.log", "controls.log", *counts):
        path = d / name
        print(hashlib.sha256(path.read_bytes()).hexdigest(), path.stat().st_size, name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    audit(parser.parse_args().directory)
