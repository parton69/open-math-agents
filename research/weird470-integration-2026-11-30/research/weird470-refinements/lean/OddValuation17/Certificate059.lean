import OddValuation17.Certificate058

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk472 : Certificate := (P (P (P (P (P (P (S (State.search 19375 24992 59 3) chunk471) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 147 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 219 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 307 D) D)) D) D) (E (J 409 D) D)) D) (E (J 543 D) D)) D) D) (E (J 1231 D) D)) (E (J 2317 D) D)) D)) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) (E (J 225 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) D) (E (J 307 D) D)) D) (E (J 341 D) D)) (E (J 363 D) D)) D) (E (J 417 D) D)) (E (J 453 D) D)) D) (E (J 555 D) D)) D) D) D) (E (J 1131 D) D)) D) D) (E (J 12455 D) D))) (E (J 85 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk472 : (State.search 19375 24992 47 3).Closed :=
  checkCertificate_sound cert_chunk472 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk473 : Certificate := (P (P (P (S (State.search 19375 24992 47 3) chunk472) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) (E (J 249 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 283 D) D)) (E (J 291 D) D)) D) D) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) (E (J 397 D) D)) D) (E (J 439 D) D)) D) D) D) D) D) D) (E (J 763 D) D)) D) (E (J 1011 D) D)) (E (J 1223 D) D)) D) (E (J 2181 D) D)) (E (J 3729 D) D)) D)) (E (J 103 D) D))) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) D) D) D) D) D) (E (J 249 D) D)) (E (J 253 D) D)) D) (E (J 259 D) D)) (E (J 263 D) D)) D) D) D) D) (E (J 285 D) D)) (E (J 291 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 329 D) D)) D) (E (J 345 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 415 D) D)) (E (J 429 D) D)) D) D) D) D) (E (J 541 D) D)) (E (J 575 D) D)) D) D) (E (J 709 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) D) (E (J 4957 D) D)) D)) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk473 : (State.search 19375 24992 41 3).Closed :=
  checkCertificate_sound cert_chunk473 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk474 : Certificate := (P (P (P (P (P (P (S (State.search 625 781 43 4) chunk464) (E (S (State.search 25625 32802 43 3) chunk466) (E (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) D))) D) (E (P (S (State.search 23125 29678 41 3) chunk469) D) (E (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) D))) D) D) (E (P (P (P (P (S (State.search 19375 24992 41 3) chunk473) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 583 D) D)) D) D) D) D) D) (E (J 699 D) D)) (E (J 725 D) D)) D) (E (J 785 D) D)) (E (J 819 D) D)) D) D) D) D) (E (J 1073 D) D)) (E (J 1149 D) D)) D) D) (E (J 1475 D) D)) D) D) (E (J 2121 D) D)) D) (E (J 3073 D) D)) D) D) (E (J 10821 D) D)) D)) (E (J 173 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) (E (J 183 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk474 : (State.search 625 781 31 4).Closed :=
  checkCertificate_sound cert_chunk474 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk475 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 155 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) (E (J 209 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk475 : (State.search 18125 23430 73 3).Closed :=
  checkCertificate_sound cert_chunk475 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk476 : Certificate := (P (P (P (P (P (S (State.search 18125 23430 73 3) chunk475) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 297 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 281 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk476 : (State.search 18125 23430 63 3).Closed :=
  checkCertificate_sound cert_chunk476 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk477 : Certificate := (P (P (S (State.search 18125 23430 63 3) chunk476) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 141 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 225 D) D)) D) D) D) (E (J 283 D) D)) D) D) (E (J 367 D) D)) D) (E (J 471 D) D)) D) D) (E (J 917 D) D)) (E (J 1407 D) D)) D)) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 159 D) D)) D) D) D) D) D) D) (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 223 D) D)) (E (J 233 D) D)) D) (E (J 257 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 459 D) D)) D) (E (J 635 D) D)) D) D) (E (J 1837 D) D)) (E (J 6109 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk477 : (State.search 18125 23430 59 3).Closed :=
  checkCertificate_sound cert_chunk477 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk478 : Certificate := (P (P (P (P (P (P (S (State.search 18125 23430 59 3) chunk477) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 169 D) D)) D) D) (E (J 177 D) D)) (E (J 179 D) D)) D) D) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) (E (J 215 D) D)) D) (E (J 225 D) D)) D) D) D) D) D) D) (E (J 289 D) D)) D) (E (J 319 D) D)) (E (J 337 D) D)) D) (E (J 383 D) D)) (E (J 413 D) D)) D) (E (J 497 D) D)) D) D) D) (E (J 915 D) D)) D) D) (E (J 3463 D) D))) D)) D) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 203 D) D)) (E (J 207 D) D)) D) (E (J 211 D) D)) (E (J 213 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 253 D) D)) D) (E (J 263 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 303 D) D)) (E (J 311 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 379 D) D)) D) D) (E (J 435 D) D)) D) (E (J 485 D) D)) D) D) D) D) D) D) (E (J 915 D) D)) D) (E (J 1297 D) D)) (E (J 1663 D) D)) D) (E (J 4137 D) D)) (E (J 19485 D) D))) (E (J 105 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk478 : (State.search 18125 23430 47 3).Closed :=
  checkCertificate_sound cert_chunk478 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk479 : Certificate := (P (P (P (S (State.search 18125 23430 47 3) chunk478) D) (E (J 125 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 309 D) D)) D) D) D) D) D) (E (J 337 D) D)) (E (J 343 D) D)) D) (E (J 357 D) D)) (E (J 363 D) D)) D) D) D) D) (E (J 407 D) D)) (E (J 417 D) D)) D) D) (E (J 453 D) D)) D) D) (E (J 501 D) D)) D) (E (J 539 D) D)) D) D) (E (J 617 D) D)) D) D) (E (J 731 D) D)) (E (J 781 D) D)) D) D) D) D) (E (J 1251 D) D)) (E (J 1439 D) D)) D) D) (E (J 2755 D) D)) D) (E (J 8043 D) D))) (E (J 133 D) D))) (E (J 145 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 469 D) D)) D) D) D) D) D) (E (J 541 D) D)) (E (J 557 D) D)) D) (E (J 591 D) D)) (E (J 611 D) D)) D) D) D) D) (E (J 741 D) D)) (E (J 775 D) D)) D) D) (E (J 913 D) D)) D) D) (E (J 1123 D) D)) D) (E (J 1345 D) D)) D) D) (E (J 1959 D) D)) D) D) (E (J 3863 D) D)) (E (J 5865 D) D)) D)) (E (J 157 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk479 : (State.search 18125 23430 41 3).Closed :=
  checkCertificate_sound cert_chunk479 _ (by decide +kernel)

end OddValuation17
