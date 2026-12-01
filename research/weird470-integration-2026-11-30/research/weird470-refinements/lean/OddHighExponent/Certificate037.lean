import OddHighExponent.Certificate036

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk296 : Certificate := (P (P (P (P (S (State.search 1463 1920 139 3) chunk295) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) (E (J 239 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) (E (J 259 D) D)) D) D) D) D) D) (E (J 281 D) D)) (E (J 285 D) D)) D) (E (J 293 D) D)) (E (J 297 D) D)) D) D) D) D) (E (J 325 D) D)) (E (J 333 D) D)) D) D) (E (J 355 D) D)) D) D) (E (J 383 D) D)) D) (E (J 407 D) D)) D) D) (E (J 449 D) D)) D) D) (E (J 507 D) D)) (E (J 531 D) D)) D) D) D) D) (E (J 711 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 253 D) D)) D) (E (J 257 D) D)) (E (J 259 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) (E (J 285 D) D)) D) D) D) D) D) (E (J 309 D) D)) (E (J 315 D) D)) D) (E (J 325 D) D)) (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 471 D) D)) D) D) (E (J 527 D) D)) D) D) (E (J 609 D) D)) (E (J 643 D) D)) D) D) D) D) (E (J 931 D) D)) (E (J 1031 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk296 : (State.search 1463 1920 131 3).Closed :=
  checkCertificate_sound cert_chunk296 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk297 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 1463 1920 131 3) chunk296) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 261 D) D)) D) D) (E (J 269 D) D)) D) (E (J 273 D) D)) (E (J 277 D) D)) D) (E (J 283 D) D)) D) D) D) D) D) (E (J 305 D) D)) D) D) D) D) D) (E (J 333 D) D)) (E (J 339 D) D)) D) (E (J 353 D) D)) (E (J 359 D) D)) D) D) D) D) (E (J 401 D) D)) (E (J 411 D) D)) D) D) (E (J 447 D) D)) D) D) (E (J 491 D) D)) D) (E (J 529 D) D)) D) D) (E (J 605 D) D)) D) D) (E (J 713 D) D)) (E (J 761 D) D)) D) D) D) D) (E (J 1199 D) D)) (E (J 1369 D) D)) D) D) (E (J 2511 D) D)) D) D)) D) D) D) D) D) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 345 D) D)) (E (J 349 D) D)) D) D) (E (J 363 D) D)) D) (E (J 373 D) D)) (E (J 379 D) D)) D) (E (J 389 D) D)) D) D) D) D) D) (E (J 433 D) D)) D) D) D) D) D) (E (J 493 D) D)) (E (J 507 D) D)) D) (E (J 535 D) D)) (E (J 551 D) D)) D) D) D) D) (E (J 655 D) D)) (E (J 683 D) D)) D) D) (E (J 785 D) D)) D) D) (E (J 939 D) D)) D) (E (J 1087 D) D)) D) D) (E (J 1457 D) D)) D) D) (E (J 2299 D) D)) (E (J 2887 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk297 : (State.search 1463 1920 113 3).Closed :=
  checkCertificate_sound cert_chunk297 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk298 : Certificate := (P (P (P (S (State.search 1463 1920 113 3) chunk297) D) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 365 D) D)) D) D) D) D) (E (J 389 D) D)) (E (J 393 D) D)) D) D) (E (J 411 D) D)) D) (E (J 423 D) D)) (E (J 431 D) D)) D) (E (J 447 D) D)) D) D) D) D) D) (E (J 503 D) D)) D) D) D) D) D) (E (J 587 D) D)) (E (J 605 D) D)) D) (E (J 647 D) D)) (E (J 669 D) D)) D) D) D) D) (E (J 831 D) D)) (E (J 875 D) D)) D) D) (E (J 1053 D) D)) D) D) (E (J 1345 D) D)) D) (E (J 1673 D) D)) D) D) (E (J 2745 D) D)) D) D) (E (J 8861 D) D)) (E (J 40751 D) D))) D)) (E (J 151 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 389 D) D)) D) D) D) D) (E (J 415 D) D)) (E (J 421 D) D)) D) D) (E (J 441 D) D)) D) (E (J 457 D) D)) (E (J 465 D) D)) D) (E (J 483 D) D)) D) D) D) D) D) (E (J 551 D) D)) D) D) D) D) D) (E (J 653 D) D)) (E (J 675 D) D)) D) (E (J 727 D) D)) (E (J 757 D) D)) D) D) D) D) (E (J 967 D) D)) (E (J 1027 D) D)) D) D) (E (J 1281 D) D)) D) D) (E (J 1743 D) D)) D) (E (J 2339 D) D)) D) D) (E (J 5143 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk298 : (State.search 1463 1920 107 3).Closed :=
  checkCertificate_sound cert_chunk298 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk299 : Certificate := (P (P (P (S (State.search 1463 1920 107 3) chunk298) D) (E (J 161 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 453 D) D)) D) D) D) D) (E (J 489 D) D)) (E (J 497 D) D)) D) D) (E (J 525 D) D)) D) (E (J 547 D) D)) (E (J 559 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) (E (J 687 D) D)) D) D) D) D) D) (E (J 853 D) D)) (E (J 891 D) D)) D) (E (J 983 D) D)) (E (J 1039 D) D)) D) D) D) D) (E (J 1483 D) D)) (E (J 1631 D) D)) D) D) (E (J 2379 D) D)) D) D) (E (J 4673 D) D)) D) (E (J 14733 D) D))) D)) (E (J 165 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 473 D) D)) D) D) (E (J 495 D) D)) D) D) D) D) (E (J 539 D) D)) (E (J 549 D) D)) D) D) (E (J 583 D) D)) D) (E (J 611 D) D)) (E (J 625 D) D)) D) (E (J 657 D) D)) D) D) D) D) D) (E (J 789 D) D)) D) D) D) D) D) (E (J 1019 D) D)) (E (J 1075 D) D)) D) (E (J 1211 D) D)) (E (J 1295 D) D)) D) D) D) D) (E (J 2065 D) D)) (E (J 2365 D) D)) D) D) (E (J 4347 D) D)) D) D) (E (J 42467 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk299 : (State.search 1463 1920 101 3).Closed :=
  checkCertificate_sound cert_chunk299 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk300 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1463 1920 101 3) chunk299) D) (E (J 177 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 585 D) D)) D) D) (E (J 619 D) D)) D) D) D) D) (E (J 689 D) D)) (E (J 707 D) D)) D) D) (E (J 765 D) D)) D) (E (J 811 D) D)) (E (J 837 D) D)) D) (E (J 897 D) D)) D) D) D) D) D) (E (J 1161 D) D)) D) D) D) D) D) (E (J 1733 D) D)) (E (J 1899 D) D)) D) (E (J 2371 D) D)) (E (J 2721 D) D)) D) D) D) D) (E (J 12523 D) D)) (E (J 54153 D) D))) D)) D) D) D) (E (J 213 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1039 D) D)) D) D) (E (J 1139 D) D)) D) D) (E (J 1267 D) D)) D) D) (E (J 1435 D) D)) D) D) D) D) (E (J 1879 D) D)) (E (J 2011 D) D)) D) D) (E (J 2563 D) D)) D) (E (J 3171 D) D)) (E (J 3609 D) D)) D) (E (J 5039 D) D)) D) D) D) D)) D)) D) D) (E (J 257 (P (P (P (P (P (P (P (P (P D D) D) (E (J 5359 D) D)) (E (J 6279 D) D)) D) D) (E (J 13377 D) D)) D) D)) D)) D) (E (J 305 D) D)) D) D) (E (J 445 D) D)) (E (J 537 D) D)) D) (E (J 969 D) (E (J 1231 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk300 : (State.search 1463 1920 67 3).Closed :=
  checkCertificate_sound cert_chunk300 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk301 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (S (State.search 77 96 41 4) chunk279) D) (S (State.power 77 96 37 1 3) chunk281)) D) D) (E (P (P (S (State.search 2387 3072 37 3) chunk284) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 147 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 199 D) D)) D) D) (E (J 251 D) D)) (E (J 279 D) D)) D) (E (J 361 D) D)) D) D) (E (J 759 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 269 D) D)) D) (E (J 321 D) D)) D) D) (E (J 479 D) D)) (E (J 587 D) D)) D) (E (J 1141 D) D)) D)) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P D (E (J 463 D) D)) D) D) (E (J 739 D) D)) D) (E (J 1331 D) D)) D) D)) D)) D) (E (J 87 (P (P D D) (E (J 4541 D) D))) D)) (E (J 95 D) D)) D) (E (J 129 D) D)) D) D) D))) (S (State.power 77 96 29 1 3) chunk288)) D) D) (S (State.power 77 96 23 1 3) chunk293)) D) (E (J 61 (P (P (S (State.search 1463 1920 67 3) chunk300) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 487 D) D)) D) D) (E (J 803 D) D)) D) (E (J 1563 D) D)) D)) (E (J 75 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk301 : (State.search 77 96 19 4).Closed :=
  checkCertificate_sound cert_chunk301 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk302 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 81 D) D)) D) D) D)) (E (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 101 (P D (E D D))) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 183 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 171 D) D)) D) (E (J 199 D) D)) D) D) (E (J 279 D) D)) (E (J 329 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk302 : (State.search 847 1064 47 4).Closed :=
  checkCertificate_sound cert_chunk302 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk303 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 147 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 139 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 201 D) D)) D) D) (E (J 283 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 255 D) D)) D) (E (J 323 D) D)) D) D) (E (J 605 D) D)) (E (J 905 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk303 : (State.search 36421 46816 53 3).Closed :=
  checkCertificate_sound cert_chunk303 _ (by decide +kernel)

end OddHighExponent
