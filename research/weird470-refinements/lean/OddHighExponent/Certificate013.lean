import OddHighExponent.Certificate012

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk104 : Certificate := (P (P (P (P (P (S (State.search 845 1098 53 3) chunk103) D) D) (E (J 211 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 453 D) D)) D) D) D) (E (J 465 D) D)) D) D) (E (J 473 D) D)) D) (E (J 479 D) D)) D) D) (E (J 489 D) D)) D) D) (E (J 499 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 529 D) D)) D) (E (J 537 D) D)) (E (J 543 D) D)) D) D) D) D) (E (J 569 D) D)) D) D) (E (J 587 D) D)) D) D) D) D) D) D) (E (J 637 D) D)) D) (E (J 653 D) D)) (E (J 663 D) D)) D) (E (J 681 D) D)) D) D) D) D) D) D) (E (J 761 D) D)) D) D) D) D) (E (J 839 D) D)) (E (J 857 D) D)) D) (E (J 895 D) D)) D) D) (E (J 965 D) D)) (E (J 991 D) D)) D) D) (E (J 1081 D) D)) D) D) (E (J 1195 D) D)) D) D) (E (J 1345 D) D)) D) D) D) D) (E (J 1727 D) D)) (E (J 1837 D) D)) D) D) (E (J 2287 D) D)) D) (E (J 2759 D) D)) (E (J 3085 D) D)) D) (E (J 4075 D) D)) D) D) D) D) D)) (E (J 233 D) D))) D) (E (J 357 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 2927 D) D)) D) D) D) (E (J 3413 D) D)) D) (E (J 3733 D) D)) D) D) D) (E (J 4625 D) D)) D) D) (E (J 5681 D) D)) D) (E (J 6733 D) D)) D) D) (E (J 9417 D) D)) D) D) (E (J 16007 D) D)) D) D) D) (E (J 521067 D) D))) (E (J 441 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk104 : (State.search 845 1098 43 3).Closed :=
  checkCertificate_sound cert_chunk104 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk105 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) (E (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 137 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 191 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 181 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 453 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk105 : (State.search 10985 14280 83 3).Closed :=
  checkCertificate_sound cert_chunk105 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk106 : Certificate := (P (P (P (P (P (P (S (State.search 10985 14280 83 3) chunk105) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) (E (J 181 D) D)) D) D) (E (J 193 D) D)) D) (E (J 203 D) D)) D) D) D) D) D) D) (E (J 251 D) D)) D) (E (J 275 D) D)) (E (J 287 D) D)) D) (E (J 321 D) D)) (E (J 341 D) D)) D) (E (J 397 D) D)) D) D) D) (E (J 625 D) D)) D) D) (E (J 1253 D) D)) D) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 217 D) D)) (E (J 223 D) D)) D) D) (E (J 241 D) D)) D) (E (J 255 D) D)) D) D) D) D) D) D) (E (J 341 D) D)) D) (E (J 381 D) D)) (E (J 409 D) D)) D) (E (J 479 D) D)) (E (J 527 D) D)) D) (E (J 671 D) D)) D) D) D) (E (J 1743 D) D)) D) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) (E (J 265 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) D) (E (J 391 D) D)) D) (E (J 447 D) D)) (E (J 483 D) D)) D) (E (J 587 D) D)) (E (J 659 D) D)) D) (E (J 901 D) D)) D) D) D) (E (J 5173 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk106 : (State.search 10985 14280 71 3).Closed :=
  checkCertificate_sound cert_chunk106 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk107 : Certificate := (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 10985 14280 71 3) chunk106) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 259 D) D)) D) D) D) D) (E (J 297 D) D)) (E (J 305 D) D)) D) D) (E (J 341 D) D)) D) (E (J 371 D) D)) D) D) D) D) D) D) (E (J 579 D) D)) D) (E (J 711 D) D)) (E (J 809 D) D)) D) (E (J 1141 D) D)) (E (J 1459 D) D)) D) (E (J 3555 D) D)) D)) D)) D) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 401 D) D)) (E (J 415 D) D)) D) D) D) D) (E (J 519 D) D)) (E (J 549 D) D)) D) D) (E (J 671 D) D)) D) (E (J 801 D) D)) D) D) D) D) D) D) (E (J 3549 D) D)) D)) D)) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 455 D) D)) D) D) (E (J 513 D) D)) (E (J 539 D) D)) D) D) D) D) (E (J 725 D) D)) (E (J 785 D) D)) D) D) (E (J 1063 D) D)) D) (E (J 1423 D) D)) D) D) D) D) D)) D)) D) D) (E (J 149 (P (P (P (P (P (P D D) D) (E (J 3211 D) D)) D) D) (E (J 16665 D) D))) D)) D) D) (E (J 231 D) D)) D) (E (J 421 D) (E (J 543 D) D))) (E (J 795 D) (E (J 1481 D) D))) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 233 D) D)) D) (E (J 427 D) D)) (E (J 817 D) D)) D)) (E (J 37 D) (E (J 37 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk107 : (State.power 5 6 13 3 3).Closed :=
  checkCertificate_sound cert_chunk107 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk108 : Certificate := (P (P (P (P (P (S (State.search 5 6 23 4) chunk72) D) (E (P (P (P (P (P (S (State.search 95 120 31 3) chunk74) (S (State.power 95 120 29 1 2) chunk75)) D) D) (S (State.power 95 120 23 1 2) chunk76)) D) (E (P (S (State.search 1805 2286 23 3) chunk79) D) (E (P (P (P (P (P (S (State.search 34295 43440 31 3) chunk80) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 (P D D)) D)) D) (E (J 139 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 183 D) D)) D) (E (J 207 D) D)) D) D) (E (J 263 D) D)) (E (J 293 D) D)) D) (E (J 387 D) D)) D) D) (E (J 877 D) D)) (E (J 1687 D) D)) D)) (E (J 61 D) D))) D) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 635 D) D)) (E (J 681 D) D)) D) D) (E (J 879 D) D)) D) (E (J 1113 D) D)) D) D) D) D) D) D)) (E (J 143 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 237 D) D)) D)) D) (E (J 39 (P (P (P D D) (E (J 611 D) D)) (E (J 1893 D) D))) D)) D) D) (E (J 49 D) D)) (E (J 55 D) D)) D) D) (E (J 113 D) D)) D) D))))) (E (J 19 (P (P (P (P (P (P (P (P (S (State.search 85 108 37 3) chunk82) D) D) (S (State.power 85 108 31 1 2) chunk83)) (S (State.power 85 108 29 1 2) chunk84)) D) D) (S (State.power 85 108 23 1 2) chunk85)) D)) (S (State.power 5 6 17 2 3) chunk91))) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 65 84 59 3) chunk94) D) D) (S (State.power 65 84 53 1 2) chunk95)) D) D) (S (State.power 65 84 47 1 2) chunk96)) D) (S (State.power 65 84 43 1 2) chunk97)) (S (State.power 65 84 41 1 2) chunk98)) D) (E (J 217 (P (P (P (P (P (P (P (P (P (S (State.search 2405 3192 237 2) chunk99) D) (E (J 3315 D) D)) D) (E (J 4405 D) D)) (E (J 5299 D) D)) D) (E (J 9089 D) D)) D) D)) (E (J 257 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 2145 D) D)) D) D) D) D) (E (J 2889 D) D)) (E (J 3115 D) D)) D) (E (J 3707 D) D)) D) D) (E (J 5261 D) D)) (E (J 6145 D) D)) D) D) (E (J 12781 D) D)) D) D)) (E (J 257 D) D)))) D) D)) (E (J 37 (P (P (S (State.search 845 1098 43 3) chunk104) (E (J 595 D) (E (J 911 D) D))) D)) (S (State.power 5 6 13 3 3) chunk107))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk108 : (State.search 5 6 13 4).Closed :=
  checkCertificate_sound cert_chunk108 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk109 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 169 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D)) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 185 D) D)) D) D) (E (J 191 D) D)) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) (E (J 223 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 223 D) D)) (E (J 227 D) D)) D) D) D) D) (E (J 255 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 191 D) D)) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 209 D) D)) D) (E (J 215 D) D)) D) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) D) D) (E (J 279 D) D)) (E (J 287 D) D)) D) D) (E (P (P (P D (E (J 293 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk109 : (State.search 55 72 131 3).Closed :=
  checkCertificate_sound cert_chunk109 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk110 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 55 72 131 3) chunk109) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 219 D) D)) D) (E (J 227 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 255 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 299 D) D)) (E (J 309 D) (E (J 313 D) D))) D) D) (E (J 345 D) (E (J 351 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (J 305 D) D)) (E (J 315 D) D)) D) D) (E (J 351 D) D)) D) D))) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 221 D) D)) (E (J 223 D) D)) D) (E (J 229 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 279 D) D)) D) (E (J 291 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) (E (J 351 D) D)) D) D) D) D) (E (J 421 D) (E (J 431 D) D))) (E (J 441 D) (E (J 451 D) D))) D) D) (E (J 517 D) (E (J 533 D) D))) D) (E (J 589 D) (E (J 611 D) D))) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 349 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 435 D) D)) (E (J 457 D) D)) D) D) (E (J 539 D) D)) D) (E (J 617 D) D)) D) D) D) D) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk110 : (State.search 55 72 113 3).Closed :=
  checkCertificate_sound cert_chunk110 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk111 : Certificate := (P (P (P (S (State.search 55 72 113 3) chunk110) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) D) D) D) D) (E (J 237 D) D)) (E (J 241 D) D)) D) (E (J 247 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 273 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) (E (J 323 D) D)) D) D) (E (J 349 D) D)) D) D) (E (J 381 D) D)) (E (J 395 D) D)) D) D) D) D) (E (J 487 D) (E (J 501 D) D))) (E (J 513 D) (E (J 529 D) D))) D) D) (E (J 619 D) (E (J 643 D) D))) D) (E (J 727 D) (E (J 761 D) D))) D) D) D) D) D) D) (E (J 2463 D) (E (J 3045 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 395 D) D)) (E (J 409 D) D)) D) D) D) D) (E (J 509 D) D)) (E (J 537 D) D)) D) D) (E (J 653 D) D)) D) (E (J 775 D) D)) D) D) D) D) D) D) (E (J 3099 D) D)) D) D))) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 231 D) D)) D) D) D) D) D) (E (J 247 D) D)) (E (J 251 D) D)) D) (E (J 257 D) D)) (E (J 261 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) (E (J 305 D) D)) D) D) (E (J 325 D) D)) D) (E (J 341 D) D)) D) D) (E (J 371 D) D)) D) D) (E (J 409 D) D)) (E (J 423 D) D)) D) D) D) D) (E (J 531 D) (E (J 547 D) D))) (E (J 563 D) (E (J 581 D) D))) D) D) (E (J 693 D) (E (J 721 D) D))) D) (E (J 831 D) (E (J 875 D) D))) D) D) D) D) D) D) (E (J 4235 D) (E (J 6309 D) D))) D)) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 439 D) D)) D) D) D) D) (E (J 557 D) D)) (E (J 593 D) D)) D) D) (E (J 737 D) D)) D) (E (J 895 D) D)) D) D) D) D) D) D) (E (J 6685 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk111 : (State.search 55 72 107 3).Closed :=
  checkCertificate_sound cert_chunk111 _ (by decide +kernel)

end OddHighExponent
