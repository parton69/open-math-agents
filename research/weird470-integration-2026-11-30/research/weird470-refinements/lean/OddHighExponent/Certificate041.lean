import OddHighExponent.Certificate040

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk328 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 173 D) D)) D) D) D)) D) D) D)) D) (E (P (S (State.search 27391 35112 47 3) chunk326) D) D)) (E (P (P (S (State.search 26117 33516 47 3) chunk327) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 245 D) D)) D) D) (E (J 305 D) D)) D) (E (J 373 D) D)) D) D) (E (J 605 D) D)) (E (J 787 D) D)) D) (E (J 2267 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk328 : (State.search 637 798 41 4).Closed :=
  checkCertificate_sound cert_chunk328 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk329 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 189 D) D)) (E (J 205 D) D)) D) (E (J 247 D) D)) D) D) (E (J 383 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1385 D) D)) (E (J 5693 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk329 : (State.search 23569 30324 53 3).Closed :=
  checkCertificate_sound cert_chunk329 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk330 : Certificate := (P (P (P (P (P (P (P (S (State.search 23569 30324 53 3) chunk329) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) (E (J 489 D) D)) D) D) (E (J 983 D) D)) (E (J 1573 D) D)) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 257 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 411 D) D)) D) D) D) (E (J 661 D) D)) D) D) (E (J 1409 D) D)) D) (E (J 9381 D) D))) D)) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) D) (E (J 251 D) D)) D) (E (J 267 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 409 D) D)) (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 579 D) D)) D) (E (J 757 D) D)) D) D) D) (E (J 2475 D) D)) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk330 : (State.search 23569 30324 39 3).Closed :=
  checkCertificate_sound cert_chunk330 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk331 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D (E (J 103 (P D D)) D)) D) (E (J 109 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 183 D) D)) D) D) (E (J 215 D) D)) D) (E (J 247 D) D)) D) D) (E (J 333 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 311 D) D)) D) D) (E (J 459 D) D)) (E (J 557 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk331 : (State.search 19747 25536 67 3).Closed :=
  checkCertificate_sound cert_chunk331 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk332 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 19747 25536 67 3) chunk331) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 315 D) D)) D) D) (E (J 423 D) D)) D) (E (J 569 D) D)) D) D) (E (J 1373 D) D)) (E (J 2875 D) D))) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 241 D) D)) (E (J 253 D) D)) D) (E (J 283 D) D)) D) D) D) (E (J 383 D) D)) D) D) (E (J 551 D) D)) D) (E (J 827 D) D)) D) D) (E (J 5505 D) D))) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 233 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) D) (E (J 323 D) D)) D) (E (J 361 D) D)) (E (J 385 D) D)) D) (E (J 445 D) D)) (E (J 487 D) D)) D) (E (J 607 D) D)) D) D) D) (E (J 1371 D) D)) D) D)) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 421 D) D)) (E (J 441 D) D)) D) D) (E (J 515 D) D)) D) (E (J 589 D) D)) D) D) D) D) D) D) (E (J 1369 D) D)) D) (E (J 2447 D) D)) (E (J 4191 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk332 : (State.search 19747 25536 47 3).Closed :=
  checkCertificate_sound cert_chunk332 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk333 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P (P D (E D D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 257 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 349 D) D)) D) (E (J 443 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk333 : (State.search 18473 23940 73 3).Closed :=
  checkCertificate_sound cert_chunk333 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk334 : Certificate := (P (P (P (P (P (P (P (S (State.search 18473 23940 73 3) chunk333) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 533 D) D)) D) D) (E (J 1177 D) D)) D)) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 207 D) D)) D) (E (J 223 D) D)) (E (J 231 D) D)) D) (E (J 251 D) D)) (E (J 265 D) D)) D) (E (J 297 D) D)) D) D) D) (E (J 407 D) D)) D) D) (E (J 605 D) D)) D) (E (J 953 D) D)) D) D) (E (J 47975 D) D))) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 397 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 991 D) D)) D) D) (E (J 4881 D) D))) D)) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 247 D) D)) D) (E (J 263 D) D)) D) D) D) D) D) D) (E (J 353 D) D)) D) (E (J 399 D) D)) (E (J 429 D) D)) D) (E (J 507 D) D)) (E (J 561 D) D)) D) (E (J 725 D) D)) D) D) D) (E (J 2167 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk334 : (State.search 18473 23940 59 3).Closed :=
  checkCertificate_sound cert_chunk334 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk335 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 637 798 41 4) chunk328) D) (E (S (State.search 23569 30324 39 3) chunk330) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (S (State.search 19747 25536 47 3) chunk332) D) (E (J 129 (P (P (P (P (P (P (P D D) D) (E (J 2291 D) D)) (E (J 3011 D) D)) D) D) (E (J 3152279 D) D))) D)) (E (J 153 D) D)) D) (E (J 253 D) (E (J 309 D) D))) D) D) (E (J 33 (P (P (P (P D (E (J 181 D) D)) D) (E (J 341 D) D)) D)) D))) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 18473 23940 59 3) chunk334) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 465 D) D)) D) (E (J 525 D) D)) D) D) D) D) D) D) (E (J 1065 D) D)) D) (E (J 1621 D) D)) (E (J 2237 D) D)) D) (E (J 11423 D) D))) D)) D) D) (E (J 133 (P (P (P (P D D) (E (J 4551 D) D)) (E (J 8665 D) D)) D)) D)) D) (E (J 181 D) D)) (E (J 229 D) D)) D) (E (J 563 D) (E (J 939 D) D))) D)) (E (J 35 (P (P (P (P D (E (J 231 D) D)) (E (J 311 D) D)) D) (E (J 1599 D) D))) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 543 D) D)) D) D)) (E (P (P (P (P D D) (E (J 599 D) D)) D) (E (J 741 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 763 D) D)) D) (E (J 1011 D) D)) (E (J 1221 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 891 D) D)) D) (E (J 1251 D) D)) (E (J 1589 D) D)) D) (E (J 3713 D) D)) D)) D) (E (J 103 (P (P (P (P (P (P (P (P D D) D) D) (E (J 1395 D) D)) D) (E (J 2535 D) D)) (E (J 4451 D) D)) D)) D)) D) D) D) (E (J 115 (P (P (P (P D D) D) D) D)) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 199 D) D)) D) D) (E (J 283 D) D)) (E (J 335 D) D)) D) D) (E (J 915 D) D)) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk335 : (State.search 637 798 23 4).Closed :=
  checkCertificate_sound cert_chunk335 _ (by decide +kernel)

end OddHighExponent
