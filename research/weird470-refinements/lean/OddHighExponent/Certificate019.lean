import OddHighExponent.Certificate018

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk152 : Certificate := (E (J 31 (P (P (P (P (P (S (State.search 575 744 43 3) chunk148) (E (J 167 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 339 D) D)) D) D) (E (J 345 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 367 D) D)) (E (J 369 D) D)) D) (E (J 375 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) D) D) D) (E (J 419 D) D)) (E (J 423 D) D)) D) (E (J 433 D) D)) D) D) (E (J 447 D) D)) (E (J 453 D) D)) D) D) (E (J 471 D) D)) D) D) (E (J 493 D) D)) D) D) (E (J 515 D) D)) D) D) D) D) (E (J 563 D) D)) (E (J 575 D) D)) D) D) (E (J 613 D) D)) D) (E (J 643 D) D)) (E (J 659 D) D)) D) (E (J 695 D) D)) D) D) D) D) D) (E (J 843 D) D)) D) D) D) D) D) (E (J 1109 D) D)) (E (J 1175 D) D)) D) (E (J 1341 D) D)) (E (J 1445 D) D)) D) D) D) D) (E (J 2475 D) D)) (E (J 2919 D) D)) D) D) (E (J 6673 D) D)) D) D)) (E (J 187 D) D))) D) (S (State.power 575 744 37 1 2) chunk149)) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 13225 17143 61 3) chunk151) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 237 D) D)) (E (J 243 D) D)) D) D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 387 D) D)) D) (E (J 441 D) D)) (E (J 477 D) D)) D) (E (J 577 D) D)) (E (J 649 D) D)) D) (E (J 879 D) D)) D) D) D) (E (J 4531 D) D))) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 343 D) D)) (E (J 355 D) D)) D) D) D) D) (E (J 427 D) D)) (E (J 447 D) D)) D) D) (E (J 525 D) D)) D) (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1431 D) D)) D) (E (J 2655 D) D)) (E (J 4839 D) D)) D)) D)) D) D) (E (J 139 (P (P (P (P (P (P (P (P (P (P D D) (E (J 1251 D) D)) D) D) (E (J 1827 D) D)) (E (J 2179 D) D)) D) D) D) D)) D)) D) (E (J 191 D) (E (J 213 D) D))) (E (J 243 D) (E (J 283 D) D))) D) (E (J 651 D) (E (J 1215 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) (E (J 193 D) D)) (E (J 247 D) D)) D) (E (J 687 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk152 : (State.power 25 31 23 1 3).Closed :=
  checkCertificate_sound cert_chunk152 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk153 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 145 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) D)) D) D) D) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 179 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 299 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 185 D) D)) (E (J 189 D) D)) D) D) D) D) (E (J 207 D) D)) (E (J 213 D) D)) D) D) (E (J 229 D) D)) D) (E (J 241 D) D)) D) D) D) D) D) D) (E (J 315 D) D)) D) (E (J 351 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk153 : (State.search 475 620 107 3).Closed :=
  checkCertificate_sound cert_chunk153 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk154 : Certificate := (P (P (P (P (P (S (State.search 475 620 107 3) chunk153) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) (E (J 249 D) D)) D) (E (J 265 D) D)) D) D) D) D) D) D) (E (J 357 D) D)) D) (E (J 403 D) D)) (E (J 431 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) D) (E (J 183 D) D)) D) (E (J 187 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 207 D) D)) (E (J 211 D) D)) D) D) D) D) (E (J 235 D) D)) (E (J 241 D) D)) D) D) (E (J 261 D) D)) D) (E (J 279 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 435 D) D)) (E (J 471 D) D)) D) (E (J 567 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 231 D) D)) D) D) D) D) (E (J 259 D) D)) (E (J 267 D) D)) D) D) (E (J 293 D) D)) D) (E (J 315 D) D)) D) D) D) D) D) D) (E (J 451 D) D)) D) (E (J 529 D) D)) (E (J 581 D) D)) D) (E (J 735 D) D)) (E (J 855 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk154 : (State.search 475 620 97 3).Closed :=
  checkCertificate_sound cert_chunk154 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk155 : Certificate := (P (P (P (P (P (P (P (S (State.search 475 620 97 3) chunk154) D) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 203 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 217 D) D)) (E (J 221 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 241 D) D)) D) (E (J 251 D) D)) D) D) (E (J 265 D) D)) D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 353 D) D)) D) D) (E (J 399 D) D)) D) (E (J 441 D) D)) D) D) D) D) D) D) (E (J 773 D) D)) D) (E (J 1029 D) D)) (E (J 1247 D) D)) D) (E (J 2261 D) D)) (E (J 3971 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) D) D) D) (E (J 233 D) D)) (E (J 235 D) D)) D) (E (J 241 D) D)) (E (J 245 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) (E (J 283 D) D)) D) D) (E (J 299 D) D)) D) (E (J 313 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 369 D) D)) (E (J 383 D) D)) D) D) D) D) (E (J 469 D) D)) (E (J 493 D) D)) D) D) (E (J 589 D) D)) D) (E (J 685 D) D)) D) D) D) D) D) D) (E (J 2037 D) D)) D) (E (J 5927 D) D))) (E (J 107 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk155 : (State.search 475 620 83 3).Closed :=
  checkCertificate_sound cert_chunk155 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk156 : Certificate := (P (P (P (P (P (S (State.search 475 620 83 3) chunk155) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 231 D) D)) D) (E (J 237 D) D)) D) D) D) D) D) (E (J 251 D) D)) D) D) D) D) D) (E (J 271 D) D)) (E (J 275 D) D)) D) (E (J 283 D) D)) (E (J 287 D) D)) D) D) D) D) (E (J 313 D) D)) (E (J 319 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 367 D) D)) D) (E (J 387 D) D)) D) D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 913 D) D)) D) (E (J 1169 D) D)) D) D) D) D) D) D)) (E (J 115 D) D))) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) D) (E (J 271 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 285 D) D)) D) D) (E (J 295 D) D)) D) (E (J 301 D) D)) (E (J 305 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) (E (J 339 D) D)) D) D) D) D) D) (E (J 375 D) D)) (E (J 383 D) D)) D) (E (J 399 D) D)) (E (J 407 D) D)) D) D) D) D) (E (J 463 D) D)) (E (J 475 D) D)) D) D) (E (J 523 D) D)) D) D) (E (J 587 D) D)) D) (E (J 643 D) D)) D) D) (E (J 755 D) D)) D) D) (E (J 933 D) D)) (E (J 1017 D) D)) D) D) D) D) (E (J 1987 D) D)) (E (J 2505 D) D)) D) D) (E (J 14891 D) D))) (E (J 133 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk156 : (State.search 475 620 73 3).Closed :=
  checkCertificate_sound cert_chunk156 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk157 : Certificate := (P (P (P (S (State.search 475 620 73 3) chunk156) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 277 D) D)) (E (J 279 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 301 D) D)) D) D) D) D) (E (J 317 D) D)) (E (J 321 D) D)) D) D) (E (J 331 D) D)) D) (E (J 341 D) D)) (E (J 345 D) D)) D) (E (J 355 D) D)) D) D) D) D) D) (E (J 389 D) D)) D) D) D) D) D) (E (J 439 D) D)) (E (J 449 D) D)) D) (E (J 471 D) D)) (E (J 483 D) D)) D) D) D) D) (E (J 561 D) D)) (E (J 581 D) D)) D) D) (E (J 655 D) D)) D) D) (E (J 757 D) D)) D) (E (J 851 D) D)) D) D) (E (J 1061 D) D)) D) D) (E (J 1447 D) D)) (E (J 1661 D) D)) D) D) D) D) (E (J 8151 D) D)) (E (J 54349 D) D))) (E (J 139 D) D))) D) (E (J 153 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 311 D) D)) D) D) D) D) D) D) (E (J 327 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 343 D) D)) D) (E (J 349 D) D)) D) D) (E (J 359 D) D)) (E (J 363 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 401 D) D)) D) D) D) D) (E (J 431 D) D)) (E (J 437 D) D)) D) D) (E (J 459 D) D)) D) (E (J 475 D) D)) (E (J 483 D) D)) D) (E (J 503 D) D)) D) D) D) D) D) (E (J 577 D) D)) D) D) D) D) D) (E (J 689 D) D)) (E (J 715 D) D)) D) (E (J 773 D) D)) (E (J 805 D) D)) D) D) D) D) (E (J 1049 D) D)) (E (J 1121 D) D)) D) D) (E (J 1431 D) D)) D) D) (E (J 2031 D) D)) D) (E (J 2889 D) D)) D) D) (E (J 8843 D) D)) D)) (E (J 159 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk157 : (State.search 475 620 67 3).Closed :=
  checkCertificate_sound cert_chunk157 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk158 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 399 D) D)) D) D) D) (E (J 407 D) D)) D) D) (E (J 415 D) D)) D) (E (J 419 D) D)) D) D) (E (J 427 D) D)) D) D) (E (J 435 D) D)) D) D) D) (E (J 447 D) D)) D) D) (E (J 457 D) D)) D) (E (J 463 D) D)) (E (J 467 D) D)) D) D) D) D) (E (J 487 D) D)) D) D) (E (J 499 D) D)) D) D) D) D) D) D) (E (J 535 D) D)) D) (E (J 547 D) D)) (E (J 553 D) D)) D) (E (J 567 D) D)) D) D) D) D) D) D) (E (J 621 D) D)) D) D) D) D) (E (J 671 D) D)) (E (J 683 D) D)) D) (E (J 707 D) D)) D) D) (E (J 749 D) D)) (E (J 765 D) D)) D) D) (E (J 817 D) D)) D) D) (E (J 881 D) D)) D) D) (E (J 961 D) D)) D) D) D) D) (E (J 1141 D) D)) (E (J 1187 D) D)) D) D) (E (J 1361 D) D)) D) (E (J 1515 D) D)) (E (J 1609 D) D)) D) (E (J 1843 D) D)) D) D) D) D) D) (E (J 3463 D) D)) D) D) D) D) D) (E (J 230503 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk158 : (State.search 28975 38440 199 2).Closed :=
  checkCertificate_sound cert_chunk158 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk159 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 451 D) D)) D) (E (J 455 D) D)) D) D) (E (J 461 D) D)) (E (J 465 D) D)) D) D) D) D) (E (J 477 D) D)) (E (J 479 D) D)) D) D) D) D) (E (J 493 D) D)) D) D) D) (E (J 505 D) D)) D) (E (J 511 D) D)) D) D) D) (E (J 525 D) D)) D) D) (E (J 537 D) D)) D) (E (J 545 D) D)) D) D) (E (J 557 D) D)) D) D) (E (J 571 D) D)) D) D) D) (E (J 591 D) D)) D) D) (E (J 609 D) D)) D) (E (J 621 D) D)) (E (J 627 D) D)) D) D) D) D) (E (J 663 D) D)) D) D) (E (J 687 D) D)) D) D) D) D) D) D) (E (J 757 D) D)) D) (E (J 781 D) D)) (E (J 793 D) D)) D) (E (J 821 D) D)) D) D) D) D) D) D) (E (J 941 D) D)) D) D) D) D) (E (J 1061 D) D)) (E (J 1089 D) D)) D) (E (J 1153 D) D)) D) D) (E (J 1271 D) D)) (E (J 1315 D) D)) D) D) (E (J 1481 D) D)) D) D) (E (J 1703 D) D)) D) D) (E (J 2023 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk159 : (State.search 28025 37200 247 2).Closed :=
  checkCertificate_sound cert_chunk159 _ (by decide +kernel)

end OddHighExponent
