import OddHighExponent.Certificate017

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk144 : Certificate := (P (P (P (P (P (S (State.search 21025 27001 51 3) chunk143) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 257 D) D)) D) D) (E (J 349 D) D)) (E (J 403 D) D)) D) (E (J 605 D) D)) D) D) (E (J 4843 D) D))) D)) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 391 D) D)) D) (E (J 511 D) D)) D) D) (E (J 1081 D) D)) (E (J 1835 D) D)) D)) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 159 D) D)) (E (J 163 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 217 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 445 D) D)) D) D) (E (J 691 D) D)) D) (E (J 1185 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk144 : (State.search 21025 27001 41 3).Closed :=
  checkCertificate_sound cert_chunk144 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk145 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) (E (J 187 D) D))) D) (E (P (P (P (P D D) D) (E (J 189 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) (E (J 233 D) D))) D) (E (J 261 D) (E (J 273 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 247 D) (E (J 255 D) D))) D) (E (J 289 D) (E (J 303 D) D))) D) D) (E (J 413 D) (E (J 447 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 215 D) D)) D) D) (E (J 259 D) D)) D) (E (J 307 D) D)) D) D) (E (J 449 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk145 : (State.search 575 744 71 3).Closed :=
  checkCertificate_sound cert_chunk145 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk146 : Certificate := (P (P (P (P (P (S (State.search 575 744 71 3) chunk145) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 249 D) (E (J 257 D) D))) D) D) (E (J 311 D) (E (J 325 D) D))) D) (E (J 381 D) (E (J 407 D) D))) D) D) (E (J 629 D) (E (J 711 D) D))) (E (J 827 D) (E (J 985 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 211 D) D)) D) D) D) (E (J 263 D) D)) D) D) (E (J 333 D) D)) D) (E (J 417 D) D)) D) D) (E (J 729 D) D)) (E (J 1009 D) D)) D) D))) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 151 D) D)) (E (J 153 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 225 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 285 D) D)) D) D) D) (E (J 387 D) (E (J 407 D) D))) D) D) (E (J 563 D) (E (J 613 D) D))) D) (E (J 853 D) (E (J 987 D) D))) D) D) (E (J 6901 D) D))) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 261 D) D)) (E (J 275 D) D)) D) (E (J 309 D) D)) D) D) D) (E (J 431 D) D)) D) D) (E (J 661 D) D)) D) (E (J 1101 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk146 : (State.search 575 744 61 3).Closed :=
  checkCertificate_sound cert_chunk146 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk147 : Certificate := (P (P (P (P (S (State.search 575 744 61 3) chunk146) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 255 D) D)) D) (E (J 281 D) D)) (E (J 297 D) D)) D) (E (J 339 D) D)) D) D) D) (E (J 491 D) (E (J 525 D) D))) D) D) (E (J 813 D) (E (J 921 D) D))) D) (E (J 1599 D) (E (J 2141 D) D))) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 275 D) D)) D) (E (J 307 D) D)) (E (J 325 D) D)) D) (E (J 375 D) D)) D) D) D) (E (J 571 D) D)) D) D) (E (J 1057 D) D)) D) (E (J 2917 D) D)) D)) D))) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) D) D) (E (J 211 D) D)) (E (J 215 D) D)) D) D) D) D) (E (J 241 D) D)) (E (J 247 D) D)) D) D) (E (J 269 D) D)) D) (E (J 287 D) D)) D) D) D) D) D) D) (E (J 399 D) D)) D) (E (J 457 D) D)) (E (J 495 D) D)) D) (E (J 603 D) D)) (E (J 681 D) D)) D) (E (J 941 D) D)) D) D) D) (E (J 6865 D) (E (J 48051 D) D)))) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 463 D) D)) D) (E (J 543 D) D)) (E (J 599 D) D)) D) (E (J 765 D) D)) (E (J 895 D) D)) D) (E (J 1401 D) D)) D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk147 : (State.search 575 744 53 3).Closed :=
  checkCertificate_sound cert_chunk147 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk148 : Certificate := (P (P (P (P (P (S (State.search 575 744 53 3) chunk147) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 235 D) D)) D) D) D) D) D) (E (J 253 D) D)) (E (J 257 D) D)) D) (E (J 263 D) D)) (E (J 267 D) D)) D) D) D) D) (E (J 289 D) D)) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) D) (E (J 335 D) D)) D) (E (J 351 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 423 D) D)) (E (J 441 D) D)) D) D) D) D) (E (J 559 D) D)) (E (J 593 D) D)) D) D) (E (J 739 D) D)) D) (E (J 897 D) D)) D) D) D) D) D) D) (E (J 6801 D) D))) (E (J 115 (P (P (P (P (P D D) D) D) D) D)) D))) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 285 D) D)) (E (J 287 D) D)) D) (E (J 293 D) D)) D) D) (E (J 299 D) D)) (E (J 301 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 327 D) D)) D) D) D) D) (E (J 347 D) D)) (E (J 351 D) D)) D) D) (E (J 365 D) D)) D) (E (J 375 D) D)) (E (J 381 D) D)) D) (E (J 393 D) D)) D) D) D) D) D) (E (J 435 D) D)) D) D) D) D) D) (E (J 497 D) D)) (E (J 511 D) D)) D) (E (J 539 D) D)) (E (J 555 D) D)) D) D) D) D) (E (J 661 D) D)) (E (J 689 D) D)) D) D) (E (J 795 D) D)) D) D) (E (J 951 D) D)) D) (E (J 1105 D) D)) D) D) (E (J 1487 D) D)) D) D) (E (J 2375 D) D)) (E (J 3007 D) D)) D) D) D)) (E (J 153 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk148 : (State.search 575 744 43 3).Closed :=
  checkCertificate_sound cert_chunk148 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk149 : Certificate := (E (J 297 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 763 D) D)) D) (E (J 773 D) D)) D) D) D) (E (J 795 D) D)) D) D) D) D) D) (E (J 831 D) D)) D) (E (J 843 D) D)) (E (J 849 D) D)) D) (E (J 863 D) D)) D) D) D) (E (J 893 D) D)) D) D) (E (J 919 D) D)) D) (E (J 937 D) D)) D) D) (E (J 965 D) D)) (E (J 975 D) D)) D) D) D) D) (E (J 1031 D) D)) (E (J 1043 D) D)) D) D) D) D) (E (J 1109 D) D)) D) D) D) (E (J 1173 D) D)) D) (E (J 1209 D) D)) D) D) D) (E (J 1289 D) D)) D) D) (E (J 1359 D) D)) D) (E (J 1413 D) D)) D) D) (E (J 1503 D) D)) D) D) (E (J 1607 D) D)) D) D) D) (E (J 1781 D) D)) D) D) (E (J 1945 D) D)) D) (E (J 2075 D) D)) (E (J 2149 D) D)) D) D) D) D) (E (J 2631 D) D)) D) D) (E (J 3065 D) D)) D) D) D) D) D) D) (E (J 5175 D) D)) D) (E (J 6533 D) D)) (E (J 7543 D) D)) D) (E (J 11013 D) D)) D) D) D) D)) (E (J 379 D) (E (J 381 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk149 : (State.power 575 744 37 1 2).Closed :=
  checkCertificate_sound cert_chunk149 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk150 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) (E (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) (E (J 123 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 225 D) D)) D) D) (E (J 273 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 173 D) D)) D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 203 D) D)) (E (J 211 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 291 D) D)) D) D) (E (J 381 D) D)) D) (E (J 495 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk150 : (State.search 13225 17143 73 3).Closed :=
  checkCertificate_sound cert_chunk150 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk151 : Certificate := (P (P (P (P (P (P (S (State.search 13225 17143 73 3) chunk150) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) D) (E (J 151 D) D)) D) (E (J 157 D) D)) D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 203 D) D)) D) (E (J 219 D) D)) (E (J 229 D) D)) D) (E (J 253 D) D)) D) D) D) (E (J 329 D) D)) D) D) (E (J 447 D) D)) D) (E (J 611 D) D)) D) D) (E (J 1641 D) D)) D)) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) D)) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 209 D) D)) (E (J 213 D) D)) D) D) (E (J 231 D) D)) D) (E (J 243 D) D)) D) D) D) D) D) D) (E (J 319 D) D)) D) (E (J 355 D) D)) (E (J 379 D) D)) D) (E (J 439 D) D)) (E (J 479 D) D)) D) (E (J 593 D) D)) D) D) D) (E (J 1303 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk151 : (State.search 13225 17143 61 3).Closed :=
  checkCertificate_sound cert_chunk151 _ (by decide +kernel)

end OddHighExponent
