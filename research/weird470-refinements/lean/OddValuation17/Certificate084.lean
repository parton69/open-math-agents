import OddValuation17.Certificate083

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk672 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 193 D) D)) D) (E (J 207 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 157 D) D)) D) D) (E (J 167 D) D)) D) (E (J 173 D) D)) D) D) D) D) D) D) (E (J 207 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk672 : (State.search 22477 29280 103 3).Closed :=
  checkCertificate_sound cert_chunk672 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk673 : Certificate := (P (P (P (P (P (P (P (S (State.search 22477 29280 103 3) chunk672) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 265 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) (E (J 185 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 257 D) D)) (E (J 269 D) D)) D) (E (J 297 D) D)) (E (J 315 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 303 D) D)) D) (E (J 337 D) D)) (E (J 357 D) D)) D) (E (J 411 D) D)) (E (J 445 D) D)) D) (E (J 543 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk673 : (State.search 22477 29280 89 3).Closed :=
  checkCertificate_sound cert_chunk673 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk674 : Certificate := (P (P (P (P (P (S (State.search 22477 29280 89 3) chunk673) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 201 D) D)) D) D) (E (J 213 D) D)) (E (J 217 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 249 D) D)) D) D) (E (J 271 D) D)) D) (E (J 289 D) D)) D) D) D) D) D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 501 D) D)) D) (E (J 613 D) D)) (E (J 693 D) D)) D) (E (J 963 D) D)) D) D) D) (E (J 8301 D) D))) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 229 D) D)) D) D) (E (J 243 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 293 D) D)) D) D) (E (J 323 D) D)) D) (E (J 351 D) D)) D) D) D) D) D) D) (E (J 531 D) D)) D) (E (J 641 D) D)) (E (J 719 D) D)) D) (E (J 971 D) D)) (E (J 1191 D) D)) D) (E (J 2301 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk674 : (State.search 22477 29280 79 3).Closed :=
  checkCertificate_sound cert_chunk674 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk675 : Certificate := (P (P (P (P (S (State.search 22477 29280 79 3) chunk674) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 281 D) D)) D) D) (E (J 301 D) D)) D) D) (E (J 325 D) D)) (E (J 335 D) D)) D) D) D) D) (E (J 401 D) D)) (E (J 417 D) D)) D) D) (E (J 485 D) D)) D) (E (J 549 D) D)) D) D) D) D) D) D) (E (J 1171 D) D)) D) (E (J 1879 D) D)) (E (J 2763 D) D)) D) (E (J 418007 D) D))) D)) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 301 D) D)) D) (E (J 315 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 373 D) D)) (E (J 385 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 497 D) D)) D) D) (E (J 595 D) D)) D) (E (J 693 D) D)) D) D) D) D) D) D) (E (J 2113 D) D)) D) (E (J 6611 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk675 : (State.search 22477 29280 71 3).Closed :=
  checkCertificate_sound cert_chunk675 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk676 : Certificate := (P (P (P (P (P (P (S (State.search 22477 29280 71 3) chunk675) D) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 401 D) D)) D) (E (J 427 D) D)) D) D) (E (J 475 D) D)) D) D) (E (J 539 D) D)) (E (J 565 D) D)) D) D) D) D) (E (J 777 D) D)) (E (J 845 D) D)) D) D) (E (J 1175 D) D)) D) (E (J 1635 D) D)) D) D) D) D)) D)) D) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 803 D) D)) D) D) (E (J 961 D) D)) D) (E (J 1119 D) D)) D) D) (E (J 1515 D) D)) D) D) (E (J 2445 D) D)) (E (J 3121 D) D)) D) D) D)) D)) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1429 D) D)) D) D) (E (J 2029 D) D)) D) (E (J 2885 D) D)) D) D) (E (J 8801 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk676 : (State.search 22477 29280 59 3).Closed :=
  checkCertificate_sound cert_chunk676 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk677 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 337 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 379 D) D)) (E (J 395 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 417 D) D)) (E (J 437 D) D)) D) D) (E (J 511 D) D)) D) D)) D) D) D) D) D) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 525 D) D)) D) D) D) D) (E (J 701 D) D)) (E (J 757 D) D)) D) D) (E (J 1011 D) D)) D) (E (J 1331 D) D)) D) D) D) D) D)) D)) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 631 D) D)) D) D) D) D) (E (J 905 D) D)) (E (J 999 D) D)) D) D) (E (J 1497 D) D)) D) (E (J 2329 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk677 : (State.search 20111 26352 109 3).Closed :=
  checkCertificate_sound cert_chunk677 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk678 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 20111 26352 109 3) chunk677) (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 665 D) D)) (E (J 707 D) D)) D) D) D) D) (E (J 1071 D) D)) (E (J 1205 D) D)) D) D) (E (J 2009 D) D)) D) (E (J 3857 D) D)) D) D)) D)) D) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 875 D) D)) (E (J 949 D) D)) D) D) D) D) (E (J 1741 D) D)) (E (J 2127 D) D)) D) D) (E (J 7229 D) D)) D)) D)) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1051 D) D)) (E (J 1157 D) D)) D) D) D) D) (E (J 2603 D) D)) (E (J 3573 D) D)) D) D)) D)) D) (E (J 139 (P (P (P (P (P (P (P (P (P D (E (J 1251 D) D)) D) D) (E (J 1825 D) D)) (E (J 2177 D) D)) D) D) D) D)) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk678 : (State.search 20111 26352 91 3).Closed :=
  checkCertificate_sound cert_chunk678 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk679 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 79 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 167 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 79 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 291 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 151 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 429 D) D)) D) (E (J 2579 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk679 : (State.search 15379 19040 37 4).Closed :=
  checkCertificate_sound cert_chunk679 _ (by decide +kernel)

end OddValuation17
