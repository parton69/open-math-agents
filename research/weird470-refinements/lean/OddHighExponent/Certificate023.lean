import OddHighExponent.Certificate022

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk184 : Certificate := (P (P (P (P (P (S (State.search 2875 3744 71 3) chunk183) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 229 D) D)) D) (E (J 233 D) D)) D) D) D) D) D) (E (J 247 D) D)) D) D) D) D) D) (E (J 265 D) D)) (E (J 269 D) D)) D) (E (J 277 D) D)) (E (J 281 D) D)) D) D) D) D) (E (J 307 D) D)) (E (J 313 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 357 D) D)) D) (E (J 377 D) D)) D) D) (E (J 413 D) D)) D) D) (E (J 461 D) D)) (E (J 481 D) D)) D) D) D) D) (E (J 625 D) D)) (E (J 669 D) D)) D) D) (E (J 861 D) D)) D) (E (J 1085 D) D)) D) D) D) D) D) D)) D)) D) D) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 315 D) D)) (E (J 317 D) D)) D) D) (E (J 329 D) D)) D) (E (J 337 D) D)) (E (J 341 D) D)) D) (E (J 351 D) D)) D) D) D) D) D) (E (J 385 D) D)) D) D) D) D) D) (E (J 433 D) D)) (E (J 443 D) D)) D) (E (J 465 D) D)) (E (J 477 D) D)) D) D) D) D) (E (J 551 D) D)) (E (J 571 D) D)) D) D) (E (J 643 D) D)) D) D) (E (J 741 D) D)) D) (E (J 831 D) D)) D) D) (E (J 1029 D) D)) D) D) (E (J 1391 D) D)) (E (J 1585 D) D)) D) D) D) D) (E (J 6615 D) D)) (E (J 21317 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk184 : (State.search 2875 3744 61 3).Closed :=
  checkCertificate_sound cert_chunk184 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk185 : Certificate := (E (J 41 (P (P (P (P (P (P (P (P (P (S (State.search 2875 3744 61 3) chunk184) (E (J 147 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 379 D) D)) (E (J 385 D) D)) D) D) (E (J 401 D) D)) D) (E (J 413 D) D)) (E (J 421 D) D)) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 489 D) D)) D) D) D) D) D) (E (J 567 D) D)) (E (J 585 D) D)) D) (E (J 623 D) D)) (E (J 645 D) D)) D) D) D) D) (E (J 791 D) D)) (E (J 831 D) D)) D) D) (E (J 991 D) D)) D) D) (E (J 1245 D) D)) D) (E (J 1521 D) D)) D) D) (E (J 2359 D) D)) D) D) (E (J 5801 D) D)) (E (J 11893 D) D))) (E (J 153 D) D))) D) D) (E (J 203 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1097 D) D)) D) D) D) D) (E (J 1337 D) D)) (E (J 1403 D) D)) D) D) (E (J 1651 D) D)) D) (E (J 1883 D) D)) (E (J 2031 D) D)) D) (E (J 2417 D) D)) D) D) D) D) D) (E (J 6253 D) D)) D) D) D)) (E (J 219 D) D))) D) D) (E (J 395 D) (E (J 479 D) D))) D) (E (J 1691 D) (E (J 16057 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 1393 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk185 : (State.power 125 156 23 1 3).Closed :=
  checkCertificate_sound cert_chunk185 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk186 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 265 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 279 D) D)) (E (J 285 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 297 D) D)) (E (J 303 D) D)) D) D) (E (J 321 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 309 D) D)) (E (J 317 D) D)) D) D) (E (J 337 D) D)) D) D) (E (J 361 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 335 D) D)) (E (J 341 D) D)) D) D) (E (J 365 D) D)) D) D) (E (J 395 D) D)) D) (E (J 419 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 331 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 373 D) D)) D) D) (E (J 403 D) D)) D) D) (E (J 439 D) D)) D) (E (J 469 D) D)) D) D) (E (J 527 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 341 D) D)) D) D) D) D) (E (J 377 D) D)) (E (J 387 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 457 D) D)) D) (E (J 489 D) D)) D) D) (E (J 553 D) D)) D) D) (E (J 641 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk186 : (State.search 2375 3120 149 3).Closed :=
  checkCertificate_sound cert_chunk186 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk187 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 2375 3120 149 3) chunk186) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 381 D) D)) D) (E (J 397 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 461 D) D)) (E (J 475 D) D)) D) D) (E (J 521 D) D)) D) D) (E (J 585 D) D)) D) (E (J 639 D) D)) D) D) (E (J 753 D) D)) D) D) (E (J 927 D) D)) (E (J 1011 D) D)) D) D) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 397 D) D)) D) (E (J 415 D) D)) (E (J 425 D) D)) D) D) D) D) (E (J 483 D) D)) (E (J 499 D) D)) D) D) (E (J 551 D) D)) D) D) (E (J 623 D) D)) D) (E (J 685 D) D)) D) D) (E (J 817 D) D)) D) D) (E (J 1027 D) D)) (E (J 1129 D) D)) D) D) D) D) (E (J 2467 D) D)) D)) D) D) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 449 D) D)) (E (J 459 D) D)) D) (E (J 481 D) D)) (E (J 495 D) D)) D) D) D) D) (E (J 577 D) D)) (E (J 597 D) D)) D) D) (E (J 675 D) D)) D) D) (E (J 785 D) D)) D) (E (J 887 D) D)) D) D) (E (J 1119 D) D)) D) D) (E (J 1559 D) D)) (E (J 1809 D) D)) D) D) D) D) (E (J 13619 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk187 : (State.search 2375 3120 131 3).Closed :=
  checkCertificate_sound cert_chunk187 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk188 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2375 3120 131 3) chunk187) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 501 D) D)) (E (J 515 D) D)) D) (E (J 545 D) D)) (E (J 561 D) D)) D) D) D) D) (E (J 669 D) D)) (E (J 697 D) D)) D) D) (E (J 807 D) D)) D) D) (E (J 967 D) D)) D) (E (J 1127 D) D)) D) D) (E (J 1529 D) D)) D) D) (E (J 2483 D) D)) (E (J 3181 D) D)) D) D) D)) D)) D) D) D) D) D) D) (E (J 165 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 765 D) D)) D) D) D) D) D) (E (J 977 D) D)) (E (J 1027 D) D)) D) (E (J 1151 D) D)) (E (J 1229 D) D)) D) D) D) D) (E (J 1899 D) D)) (E (J 2151 D) D)) D) D) (E (J 3673 D) D)) D) D) (E (J 15217 D) D))) D)) D) (E (J 173 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1013 D) D)) D) D) D) D) D) (E (J 1425 D) D)) (E (J 1537 D) D)) D) (E (J 1831 D) D)) (E (J 2031 D) D)) D) D) D) D) (E (J 4893 D) D)) (E (J 6993 D) D)) D) D)) D)) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1225 D) D)) D) D) D) D) D) (E (J 1881 D) D)) (E (J 2079 D) D)) D) (E (J 2659 D) D)) (E (J 3103 D) D)) D) D) D) D) (E (J 29017 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk188 : (State.search 2375 3120 107 3).Closed :=
  checkCertificate_sound cert_chunk188 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk189 : Certificate := (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 157 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 145 D) D)) D) (E (J 167 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 471 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk189 : (State.search 625 781 43 4).Closed :=
  checkCertificate_sound cert_chunk189 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk190 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) (E (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 139 D) D)) D) D) (E (J 163 D) D)) (E (J 175 D) D)) D) (E (J 203 D) D)) D) D) (E (J 289 D) D)) (E (J 345 D) D)) D) D) (E (J 985 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 173 D) D)) D) (E (J 193 D) D)) D) D) (E (J 239 D) D)) (E (J 263 D) D)) D) (E (J 337 D) D)) D) D) (E (J 661 D) D)) (E (J 1037 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk190 : (State.search 25625 32802 43 3).Closed :=
  checkCertificate_sound cert_chunk190 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk191 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) (E (J 105 (P D (E D D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 195 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) (E (J 309 D) D)) (E (J 371 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 167 D) D)) D) D) (E (J 193 D) D)) D) (E (J 219 D) D)) D) D) (E (J 283 D) D)) (E (J 317 D) D)) D) (E (J 431 D) D)) D) D) (E (J 1141 D) D)) (E (J 3031 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk191 : (State.search 23125 29678 47 3).Closed :=
  checkCertificate_sound cert_chunk191 _ (by decide +kernel)

end OddHighExponent
